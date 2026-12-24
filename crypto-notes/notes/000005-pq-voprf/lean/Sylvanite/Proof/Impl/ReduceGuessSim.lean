import Sylvanite.Proof.Impl.ReduceGuess
import Sylvanite.Spec.Cost.LayerGuess
import Sylvanite.Proof.Math.Cost.LayerMain
import Sylvanite.Proof.Math.Final.Guess
/-! The layer `guessLayer` does what `Scheme.others` does. -/
open ENNReal Aeneas Aeneas.Std sylvanite_core sylvanite_reduce

namespace Sylvanite.Impl.Guess
open Final Bridge Code Cost Model Scheme Privacy Trie
open _root_.Sylvanite.Comp hiding pure

/-- The answer can be written and read back. -/
def Tidy (q : Srv) (r : q.Ans ℕ) : Prop :=
  (∀ x ∈ (Reply.of q r).leak, x < 256) ∧ clip (Reply.of q r).enc = (Reply.of q r).enc

/-- What is known of the API of suite `id` and of the scheme `S`. -/
structure Ground (id : U8) (S : Scheme Bytes (RB Bytes Block) ℕ) where
  own : ∀ O, @Own O (Hashing.oracle O) id S
  fresh : S.Fresh
  total : ∀ O, @Api.Total O (Hashing.oracle O) id
  keeps : ∀ O, @Keeps O (Hashing.oracle O) id
  seed : S.seed = uniformDigest
  upkeep : ∀ O s b pk, Val O (S.keyGen s) (0, some (b, pk)) → Val O (S.upkeep b) (0, some pk)

def WfP (m : ℕ) : guess.GuessPhase → Prop
  | .Fresh => True
  | .Ready st | .Seeding st | .Passing st => Wf m st

/-- 1 in the Seeding phase; in the Ready phase, 0 for opcodes above 10, 6 for opcodes 0 and 1, and the opcode itself
otherwise. 0 in any other phase. -/
def kind : guess.GuessPhase → U8 → ℕ
  | .Seeding _, _ => 1
  | .Ready _, op => if op > 10#u8 then 0 else if op.val < 2 then 6 else op.val
  | _, _ => 0

/-- At most five strings, each below 2^30 bytes. -/
def Brief (m : List Bytes) : Prop := m.length ≤ 5 ∧ ∀ b ∈ m, b.length < 2 ^ 30

theorem Brief.short {m} (h : Brief m) : Cost.Short m :=
  ⟨h.1.trans_lt (by norm_num), fun b hb => (h.2 b hb).trans (by norm_num)⟩

/-- Bounds on the steps, hash calls and hashed bytes of one step, and on the keys made. -/
structure Priced (id : U8) (col : U128) (s h b e : ℕ → ℕ) : Prop where
  lens : ∀ O w x, @guess.mint (Hasher.oracle O) id w = .ok (some x) → Fit x.1
  cost : ∀ O p op m w, WfP 0 p → w.val.length ≤ num(digestWords) → Brief (ofMsg m) →
    ((guessProgram id col).code p op m w O).val.isSome →
    ((guessProgram id col).code p op m w O).steps ≤ s (kind p op) + e (kind p op) * size (ofMsg m) ∧
    ((guessProgram id col).code p op m w O).asked.length ≤ h (kind p op) ∧
    (((guessProgram id col).code p op m w O).asked.map List.length).sum ≤
      b (kind p op) + e (kind p op) * size (ofMsg m) ∧
    ∀ x ∈ ((guessProgram id col).code p op m w O).asked, x.length < 2 ^ 31
  reply : ∀ O p op m w p' x, WfP 0 p → Brief (ofMsg m) → (guessProgram id col).step O p op m w = .ok (p', .Return x) →
    size (ofMsg x) ≤ 2 ^ 27 + size (ofMsg m)
  few : ∀ k, h k ≤ Env.fuel

theorem Wf.mono {m m' st} (e : m ≤ m') (h : Wf m' st) : Wf m st :=
  { h with room := by have := h.room; omega }

theorem wordLaw_eq (n) : wordLaw n = (PMF.uniformOfFintype (Fin n → Word)).map List.ofFn := by
  rw [← piPMF_uniform]
  induction n with
  | zero => rw [wordLaw, show (List.ofFn : (Fin 0 → Word) → _) = fun _ => [] from funext fun _ => List.ofFn_zero]
            exact (PMF.map_const ..).symm
  | succ n ih =>
    rw [wordLaw, ih, piPMF_fin_succ, PMF.map_bind]
    simp [PMF.map_comp, Function.comp_def, List.ofFn_succ]

theorem fuel2 : ∃ n, Env.fuel = n + 1 + 1 := ⟨2 ^ 64 - 2, by norm_num [Env.fuel]⟩

variable {id : U8} {col : U128} {S : Scheme Bytes (RB Bytes Block) ℕ} (Γ : Ground id S)
  {cs ch cb ce : ℕ → ℕ} (π : Priced id col cs ch cb ce) {H : Bytes → Block}

abbrev Down := timed.Adv One fun q => q.srv.Ans ℕ

noncomputable abbrev go (id : U8) (col : U128) (n : ℕ) (p : guess.GuessPhase) (b : Bool) (m : Msg) (ws : List Word) :
    Down (Option (guess.GuessPhase × List Bytes)) :=
  (layerEnv (guessProgram id col) oneBelow).go (guessProgram id col) n p b m ws

include π in
/-- A step whose result is described by `post` under every function. -/
theorem fine {p op m ws} (hm : Brief m) (hw : ws.length ≤ num(digestWords)) (hp : WfP 0 p)
    {post : (Bytes → Block) → guess.GuessPhase × act.Act → Prop}
    (hs : ∀ O m' w, ofMsg m' = m → wordsV w.val = ws →
      WP.spec (@guess.step (Hasher.oracle O) id col p op m' w) (post O)) :
    ∃ m' w, toMsg m = some m' ∧ ofMsg m' = m ∧ toVec (u64s ws) = some w ∧ w.val.length ≤ num(digestWords) ∧
      ((guessProgram id col).code p op m' w).Fine Env.fuel ∧
      ∀ O, ∃ o, (guessProgram id col).step O p op m' w = .ok o ∧ post O o := by
  obtain ⟨m', e1, e2⟩ := toMsg_some hm.short
  obtain ⟨w, e3, e4⟩ := toVec_some (l := u64s ws) (by simp; omega)
  have k := fun O => hs O m' w e2 (by rw [e4, wordsV_u64s])
  have l : w.val.length ≤ num(digestWords) := by simpa [e4]
  have t := code_total (t := fun O => (guessProgram id col).stepTr O p op m' w) k
  exact ⟨m', w, e1, e2, e3, l, ⟨(guessProgram id col).seq p op m' w, t, fun O =>
    (π.cost O p op m' w hp l (e2 ▸ hm) (t O)).2.1.trans (π.few _)⟩, fun O => WP.spec_imp_exists (k O)⟩

include π in
theorem advance {p op m ws} (hm : Brief m) (hw : ws.length ≤ num(digestWords)) (hp : WfP 0 p)
    {post : (Bytes → Block) → guess.GuessPhase × act.Act → Prop}
    (hs : ∀ O m' w, ofMsg m' = m → wordsV w.val = ws →
      WP.spec (@guess.step (Hasher.oracle O) id col p op m' w) (post O)) :
    ∃ o, post H o ∧ ∀ n, Eqv (fix H (go id col (n + 1) p false (op, m) ws))
      (next (guessProgram id col) oneBelow H n (some o)) := by
  obtain ⟨m', w, e1, -, e3, -, f, k⟩ := fine π hm hw hp hs
  obtain ⟨o, e, h⟩ := k H
  exact ⟨o, h, fun n => go_step _ _ e1 e3 f e⟩

theorem brief_clip {m : List Bytes} (h : m.length ≤ 5) : Brief (clip m) :=
  ⟨by simp [Cost.clip]; omega, fun b h => ((clip_short m).2 b h).trans_lt (by norm_num)⟩

theorem size_clip {m : List Bytes} (h : m.length ≤ 5) : size (clip m) ≤ 2 ^ 27 := by
  have := List.sum_le_card_nsmul ((clip m).map (·.length + 1)) (2 ^ 24 + 1) (by
    simp only [List.mem_map]; rintro _ ⟨b, h, rfl⟩; have := (clip_short m).2 b h; omega)
  have l : (clip m).length ≤ 5 := by simp [Cost.clip]; omega
  rw [List.length_map, smul_eq_mul] at this
  exact this.trans ((Nat.mul_le_mul_right _ l).trans (by norm_num))

/-- Steps that return their message. -/
theorem echo_spec {O st op} (p : guess.GuessPhase) (hp : p = .Passing st ∨ p = .Ready st ∧ op > 10#u8) (m w) :
    WP.spec (@guess.step (Hasher.oracle O) id col p op m w) fun o => o = (.Ready st, .Return m) := by
  rcases hp with rfl | ⟨rfl, h⟩ <;> unfold guess.step <;> dsimp only
  · exact (WP.spec_ok _).2 rfl
  · rw [if_pos h]; exact (WP.spec_ok _).2 rfl

include π in
theorem echo {st op} (p : guess.GuessPhase) (hp : p = .Passing st ∨ p = .Ready st ∧ op > 10#u8) (h : Wf 0 st) {m}
    (hm : Brief m) (n) : Eqv (fix H (go id col (n + 1) p false (op, m) []))
      (Pure.pure (some (.Ready st, m))) := by
  obtain ⟨_, ⟨x, rfl, rfl⟩, e⟩ := advance π (H := H) (p := p) (op := op) (ws := []) hm (by simp)
    (by rcases hp with rfl | ⟨rfl, -⟩ <;> exact h)
    (post := fun _ o => ∃ x, ofMsg x = m ∧ o = (.Ready st, .Return x))
    fun O m' w e _ => WP.spec_mono (echo_spec p hp m' w) fun _ h => ⟨m', e, h⟩
  exact e n

/-- Numbers below 2^128 and strings below 2^30 bytes, in the five calls that the layer serves. -/
def Small : Srv → Prop
  | .key src => ∀ x ∈ src, x.1 < 2 ^ 128 ∧ x.2.length < 2 ^ 30
  | .corrupt j | .upkeep j => j < 2 ^ 128
  | .eval j t r => j < 2 ^ 128 ∧ t.length < 2 ^ 30 ∧ r.length < 2 ^ 30
  | .check j t x y => j < 2 ^ 128 ∧ t.length < 2 ^ 30 ∧ x.length < 2 ^ 30 ∧ y.length < 2 ^ 30
  | _ => False

open Classical in
noncomputable def wBig (q : Srv) : ℕ := if Small q then 0 else 1

theorem Small.short {q} (h : Small q) : Brief (srvMsg q).2 := by
  rcases q with (_ | ⟨j, l⟩) | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [Small, Option.mem_def, Option.some.injEq, forall_eq'] at h <;>
    simp [Brief, srvMsg] <;> omega

/-- The state of the wrapper and that of the machine. -/
def Rel (H : Bytes → Block) (K : List Bytes) (m : ℕ) (s : S.Servers × Bool) (p : Option guess.GuessPhase) : Prop :=
  ∃ st, p = some (.Ready st) ∧ Wf m st ∧
    @Holds H (Hashing.oracle H) id S (Γ.own H) col K s.1.keys s.1.labels s.2 st

abbrev good : ∀ q : One, q.srv.Ans ℕ → Prop := fun q => Tidy q.srv

/-- The machine's answer to a call. -/
noncomputable def served (id : U8) (col : U128) (q : Srv) (p : guess.GuessPhase) :
    Down (q.Ans ℕ × Option guess.GuessPhase) :=
  (fun o => ((Reply.dec (o.elim [] Prod.snd)).to q, o.map Prod.fst)) <$>
    go id col Env.fuel p false (srvMsg q) []

theorem own_fix (q : Srv) (s : S.Servers × Bool) :
    Eqv (fix H (S.ownCall (M := timed) q s))
      ((fun o => (o.1, o.2, s.2)) <$> coin ((S.servers q s.1).eval H)) := by
  rw [ownCall, fix_map]; exact (fix_hon _).map _

include π in
theorem keyed_sim (k) (q : Srv) {j} (hq : Keyed q = some j) (hs : Small q) {K m s p}
    (h : Rel Γ (col := col) H K m s (some p)) :
    Sim good (fun o o' => o.1 = o'.1 ∧ Rel Γ (col := col) H K m o.2 o'.2) 0
      (fix H (S.others (M := timed) col.val k q s)) (fix H (served id col q p)) := by
  letI := Hashing.oracle H
  obtain ⟨st, ⟨⟩, w, h⟩ := h
  obtain ⟨n, en⟩ := fuel2
  have hj : j < 2 ^ 128 := by cases q <;> cases hq <;> first | exact hs | exact hs.1
  obtain ⟨⟨p, a⟩, c, e⟩ := advance π (H := H) (p := .Ready st) (ws := []) hs.short (by simp)
    (w.mono (Nat.zero_le _)) fun O m' w e _ =>
      @keyed_spec O (Hashing.oracle O) id S (Γ.own O) (Γ.total O) col st q j hq hj m' e w
  rw [served, fix_map, en]
  refine Sim.congr (.refl _) ((e _).map _) ?_
  rcases c with ⟨c, rfl, x, rfl, hx⟩ | ⟨c, rfl, x, rfl, hx⟩
  · obtain ⟨g, e1, e2, cast⟩ : ∃ g : One, oneBelow.dec (ofMsg x) = some g ∧ ∃ f : g.srv.Ans ℕ → q.Ans ℕ,
        fix H (S.others (M := timed) col.val k q s) = (fun r => (f r, s)) <$> Comp.ask g ∧
        ∀ y : Reply, f (y.to g.srv) = y.to q := by
      rw [hx]; rw [h.told] at c
      cases q <;> cases hq
      · exact c.elim
      · exact ⟨.upkeep, rfl, _root_.id, congrArg (fix H) (if_pos c), fun _ => rfl⟩
      · exact ⟨.eval .., rfl, _root_.id, congrArg (fix H) (if_pos c), fun _ => rfl⟩
      · exact ⟨.check .., rfl, _root_.id, congrArg (fix H) (if_pos c), fun _ => rfl⟩
    rw [cast.1, next, e1]
    erw [map_bind]
    refine (Sim.ask g).bind0 ?_
    rintro r _ ⟨rfl, t⟩
    refine Sim.congr (.refl _) ((echo π _ (.inl rfl) (w.mono (Nat.zero_le _)) (brief_clip (by cases g <;> exact Nat.le_succ 4)) n).map _)
      (Sim.pure ⟨?_, st, rfl, w, h⟩)
    show e2 r = (Reply.dec (clip (Reply.of g.srv r).enc)).to q
    rw [t.2, ← cast.2, Reply.through _ _ t.1]
  · have v := hx K s.1 s.2 h
    have v' : (S.servers q s.1).eval H = PMF.pure ((Reply.dec (ofMsg x)).to q, s.1) := v
    have e1 : S.others (M := timed) col.val k q s = S.ownCall q s := by
      rw [h.told] at c
      cases q <;> cases hq
      · rfl
      all_goals exact if_neg c
    rw [e1]
    exact Sim.congr ((own_fix q s).trans (v' ▸ (Eqv.coin_pure _).map _)) (.refl _)
      (Sim.pure ⟨rfl, st, rfl, w, h⟩)

theorem coin_bind' {G α β : Type} {RG : G → Type} (p : PMF α) (f : α → PMF β) :
    Eqv (coin (p.bind f) : Comp G RG β) (coin p >>= fun a => coin (f a)) :=
  fun _ _ _ => by simp [PMF.map_bind, Function.comp_def]

theorem seed_law : (PMF.uniformOfFintype Digest).map List.ofFn = wordLaw (num(digestWords)#usize).val :=
  (wordLaw_eq num(digestWords)).symm

include π in
/-- KeyGen on a fresh seed. -/
theorem seeding_sim {K m st} {s : S.Servers} {bit} (w : Wf (1 + m) st)
    (h : @Holds H (Hashing.oracle H) id S (Γ.own H) col K s.keys s.labels bit st) (src n) :
    Sim good (fun o o' => ∃ p x, o' = some (p, x) ∧ o.1 = (Reply.dec x).to (.key src) ∧
        Rel Γ (col := col) H K m (o.2, bit) (some p)) 0
      (coin (S.seed.bind fun seed => ((S.keyGen seed).eval H).map fun r =>
        (([r.1], r.2.map fun k => (k.2, S.ref k.1)), { s with keys := s.keys ++ [r.2] })))
      (next (guessProgram id col) oneBelow H (n + 1) (some (.Seeding st, .Draw num(digestWords)#usize false))) := by
  rw [next, ← seed_law, Γ.seed, PMF.bind_map]
  intro τ g I hI t ht
  simp only [coin_bind, run_sample, run_coin, PMF.bind_map, PMF.map_bind]
  refine Lift.bind_same _ fun d _ => ?_
  obtain ⟨⟨p, a⟩, ⟨st', x, o, rfl, w', rfl, v, hx, k⟩, e⟩ := advance π (H := H) (p := .Seeding st)
    (op := 0#u8) (m := []) (ws := List.ofFn d) ⟨by simp, by simp⟩ (by simp) (w.mono (Nat.zero_le _))
    fun O m' ws _ e => @seeding_spec O (Hashing.oracle O) id S (Γ.own O) (Γ.total O) col st m (Γ.keeps O) w
      0#u8 m' ws (by simpa [wordsV] using congrArg List.length e) d e.symm
      (Γ.seed ▸ mem_uniformDigest.2 ⟨d, rfl⟩) (Γ.upkeep O _) (π.lens O _)
  have v' : (S.keyGen (encD d)).eval H = PMF.pure (0, o) := v
  simp only [Function.comp_apply]
  erw [e n τ g t, v', PMF.pure_map, PMF.pure_map]
  refine Lift.pure ⟨⟨_, _, rfl, ?_, st', rfl, w', k _ _ _ _ h⟩, rfl, ht⟩
  rw [hx]; exact (Reply.through (.key none) _ (by simp [Reply.of])).symm

include Γ in
/-- `newSeed` on a label that was not used. -/
theorem new_seed (src) (s : S.Servers) (hs : ∀ y ∈ src, y ∉ s.labels) :
    ∃ p : PMF (Log ℕ fun _ => Bytes), (S.newSeed src s).eval H = p.bind fun ms =>
      S.seed.map fun x => (some x, { s with masters := ms, labels := src.toList ++ s.labels }) := by
  rcases src with _ | ⟨j, l⟩
  · exact ⟨PMF.pure s.masters, by rw [PMF.pure_bind]; exact (eval_map ..).trans (by rw [eval_coin]; rfl)⟩
  · refine ⟨(ro (fun _ => S.master) j s.masters).map Prod.snd, ?_⟩
    simp only [newSeed, if_neg (hs _ rfl), Γ.fresh _ _, PMF.bind_map]
    rfl

include π in
theorem key_sim (k) (hk : Tidy (.key none) k) (src) (hs : Small (.key src)) {m s p}
    (h : Rel Γ (col := col) H (Reply.of (.key none) k).enc (1 + m) s (some p)) :
    Sim good (fun o o' => o.1 = o'.1 ∧ Rel Γ (col := col) H (Reply.of (.key none) k).enc m o.2 o'.2) 0
      (fix H (S.others (M := timed) col.val k (.key src) s)) (fix H (served id col (.key src) p)) := by
  letI := Hashing.oracle H
  obtain ⟨st, ⟨⟩, w, h⟩ := h
  obtain ⟨n, en⟩ := fuel2
  have room := w.room
  obtain ⟨⟨p, a⟩, c, e⟩ := advance π (H := H) (p := .Ready st) (ws := []) hs.short (by simp)
    (w.mono (Nat.zero_le _)) fun O m' ws e _ =>
      @key_spec O (Hashing.oracle O) id S (Γ.own O) col st m w src hs m' e ws
  rw [served, fix_map, en]
  refine Sim.congr (.refl _) ((e _).map _) ?_
  have cnt := h.count
  rcases c with ⟨x, i, rfl, hx, hi, rfl, c⟩ | ⟨tr, ok, c, r⟩
  · obtain ⟨⟨j, l⟩, ⟨⟩, hy⟩ := c _ _ _ _ h
    have w' : Wf m { st with count := i } := { w with room := by dsimp only; omega }
    have a : (Reply.dec (ofMsg x)).to (.key (some (j, l))) = ([], none) := by rw [hx]; rfl
    rw [others]
    split
    · rw [ownCall, Scheme.servers, newSeed, if_pos hy]
      refine Sim.pure ⟨a.symm, _, rfl, w', ?_⟩
      have := h.skip hi fun b => (h.early b).le
      rwa [← h.told] at this ⊢
    · rw [newSeed, if_pos hy]
      refine Sim.pure ⟨a.symm, _, rfl, w', ?_⟩
      have f : st.told = false := by
        rw [h.told]; by_contra b; have := h.early (by simpa using b); simp_all
      have := h.skip hi (b := false) nofun
      exact f ▸ this
  · obtain ⟨fr, r⟩ := r _ _ _ _ h
    obtain ⟨ms, es⟩ := new_seed Γ (H := H) src s.1 fr
    rcases c with ⟨c, x, i, rfl, hx, hi, rfl⟩ | ⟨c, rfl, rfl⟩
    · have c' : s.1.keys.length = col.val := cnt ▸ congrArg UScalar.val c
      rw [others, if_neg (not_not.2 c'), fix_map]
      refine Sim.congr ((fix_hon _).map _) (.refl _) (Sim.left (Eqv.coin_iff.1 (.refl _)) fun o ho => ?_)
      rw [es] at ho
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ho
      obtain ⟨_, -, _, -, rfl⟩ := ho
      refine Sim.pure ⟨?_, _, rfl, ⟨w.keys, ok, by dsimp only at hi ⊢; omega, w.chal, w.vals⟩,
        r.skip hi fun _ => c'.ge⟩
      show k = (Reply.dec (ofMsg x)).to _
      rw [hx, h.chal]; exact (Reply.through (.key none) k hk.1).symm
    · have c' : s.1.keys.length ≠ col.val := fun e => c (UScalar.eq_of_val_eq (cnt.trans e))
      rw [others, if_pos c']
      refine Sim.congr (own_fix _ _) (.refl _) (Sim.map ?_)
      have : (S.servers (.key src) s.1).eval H = ms.bind fun ms => S.seed.bind fun seed =>
          ((S.keyGen seed).eval H).map fun r => (([r.1], r.2.map fun k => (k.2, S.ref k.1)),
            { s.1 with masters := ms, labels := src.toList ++ s.1.labels, keys := s.1.keys ++ [r.2] }) := by
        rw [Scheme.servers, eval_bind, es, PMF.bind_bind]
        simp only [PMF.bind_map, Function.comp_def, eval_bind]
        rfl
      rw [this]
      refine Sim.congr (coin_bind' _ _) (.refl _)
        (Sim.left (Eqv.coin_iff.1 (.refl _)) fun ms _ => ?_)
      refine (seeding_sim Γ π (m := m) (st := { st with labels := tr })
        (s := { s.1 with masters := ms, labels := src.toList ++ s.1.labels })
        ⟨w.keys, ok, w.room, w.chal, w.vals⟩ r src n).mono ?_ le_rfl
      rintro o _ ⟨p, x, rfl, h1, h2⟩
      exact ⟨h1, h2⟩

/-- The forgery can be written. -/
def Writable (f : Forgery) : Prop :=
  f.2.1.length < 2 ^ 30 ∧ ∀ io ∈ f.2.2, io.1.length < 2 ^ 30 ∧ io.2.length < 2 ^ 30

include π in
theorem finish_fix {st} (w : Wf 0 st) (ms : List Msg) (h : ∀ m ∈ ms, m.1 > 10#u8 ∧ Brief m.2) :
    Eqv (fix H ((guessLayer id col).finish ms (2 ^ 128) (.Ready st))) (Pure.pure (some (ms.map Prod.snd))) := by
  obtain ⟨n, en⟩ := fuel2
  induction ms with
  | nil =>
    rw [show 2 ^ 128 = (2 ^ 128 - 1) + 1 by norm_num, Layer.finish, Env.andThen, fix_bind, en]
    exact ((echo π _ (.inr ⟨rfl, by decide⟩) w ⟨by simp, by simp⟩ _).bind fun _ => .refl _).trans (.refl _)
  | cons m ms ih =>
    rw [Layer.finish, Env.andThen, fix_bind, en]
    refine ((echo π _ (.inr ⟨rfl, (h m (by simp)).1⟩) w (h m (by simp)).2 _).bind
      fun _ => .refl _).trans ?_
    exact (congrArg (Eqv · _) (fix_map ..)).mpr ((ih fun x hx => h x (by simp [hx])).map _)

theorem out_ok {f} (h : Writable f) : ∀ m ∈ (guessLayer id col).out f, m.1 > 10#u8 ∧ Brief m.2 := by
  simp only [List.forall_mem_cons, List.forall_mem_map]
  exact ⟨⟨by decide, by simp, by simpa using h.1⟩, fun io x => ⟨by decide, by simp, by simpa using h.2 io x⟩⟩

theorem result_out (f : Forgery) :
    (guessLayer id col).result (((guessLayer id col).out f).map Prod.snd) = f.2 := by
  simp [Function.comp_def]

/-- The wrapper for one key number. -/
noncomputable def guessAt (S : Scheme Bytes (RB Bytes Block) ℕ) (i : ℕ)
    (A : timed.Adv Srv (Srv.Ans ℕ) Forgery) : OneAdv timed ℕ := fun k =>
  (fun o => o.1.2) <$> wrap (S.others i k) A ({}, false)

/-- What the theorems ask of the adversary. -/
structure Tame (A : timed.Adv Srv (Srv.Ans ℕ) (Option Forgery)) (u : ℕ) : Prop where
  keys : Calls A Srv.wKey u
  few : u < 2 ^ 128
  small : Calls A wBig 0
  out : A.Bound (fun _ => 0) 0 fun o => ∀ f ∈ o, Writable f

include π in
theorem start_spec (m) (hm : m.length ≤ 5) : ∃ m' w, toMsg (clip m) = some m' ∧ ofMsg m' = clip m ∧ toVec (u64s []) = some w ∧
    w.val.length ≤ num(digestWords) ∧ ((guessProgram id col).code .Fresh 0#u8 m' w).Fine Env.fuel ∧
    ∀ O, ∃ o, (guessProgram id col).step O .Fresh 0#u8 m' w = .ok o ∧ ∃ x, ofMsg x = clip m ∧
      o = (.Ready ⟨x, false, 0#u128, .Empty, .Empty⟩, .Return (alloc.vec.Vec.new _)) :=
  fine π (p := .Fresh) (brief_clip hm) (by simp) trivial fun O m' w e _ => by
    unfold guess.step; exact (WP.spec_ok _).2 ⟨m', e, rfl⟩

theorem start_wf {x k u} (e : ofMsg x = Cost.clip (Reply.of (.key none) k).enc) (hu : u < 2 ^ 128) :
    Wf u ⟨x, false, 0#u128, .Empty, .Empty⟩ :=
  ⟨ok_empty, ok_empty, by simpa, ⟨by simpa [ofMsg] using (e ▸ brief_clip (Nat.le_succ 4) : Brief (ofMsg x)).1, fun v hv => by
    have m : bytesV v.val ∈ ofMsg x := List.mem_map_of_mem hv
    have := (clip_short _).2 _ (e ▸ m)
    simpa [bytesV] using this⟩, Leak.Bound.All.nil _⟩

theorem bound_support {Q α σ Q' : Type} {R : Q → Type} {R' : Q' → Type} {c : Comp Q R α} {P}
    (h : c.Bound (fun _ => 0) 0 P) (k : ∀ q, σ → Comp Q' R' (R q × σ)) (s) :
    (c.sim k s).Bound (fun _ => 0) 0 fun o => P o.1 :=
  (h.sim' (fun _ => True) (fun q s _ => .of_cost (Cost.zero _)) trivial).mono le_rfl fun _ h => h.1

/-- A fact about all results of the right side may be used. -/
theorem sim_know {G α β : Type} {RG : G → Type} {good : ∀ g, RG g → Prop} {Ψ : α → β → Prop} {ε P}
    {c : Comp G RG α} {c' : Comp G RG β} (s : Sim good Ψ ε c c') (h : c'.Bound (fun _ => 0) 0 P) :
    Sim good (fun a b => Ψ a b ∧ P b) ε c c' := fun τ g I hI t ht =>
  (s τ g I hI t ht).mono_support fun a ha b hb x => ⟨⟨x.1, by
    clear s x ha
    induction c' generalizing t with
    | pure a => cases (PMF.mem_support_pure_iff _ _).1 hb; exact h
    | query q k ih =>
      obtain ⟨o, ho, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
      exact ih _ (h.2 _) _ (hI _ _ ht o ho).2 hb
    | sample p k ih =>
      obtain ⟨o, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
      exact ih _ (h _) _ ht hb⟩, x.2⟩

include Γ π in
theorem run_sim {A u} (hA : Tame A u) (k) (hk : Tidy (.key none) k) :
    Sim good Eq 0 (fix H (guessAt S col.val ((·.getD (0, [], [])) <$> A) k))
      (fix H ((·.getD ([], [])) <$> (guessLayer id col).run (fun _ => A) k)) := by
  letI := Hashing.oracle H
  obtain ⟨n, en⟩ := fuel2
  obtain ⟨m', w, e1, -, e3, -, f, st⟩ := start_spec π (Reply.of (.key none) k).enc (Nat.le_succ 4)
  obtain ⟨_, e, x, hx, rfl⟩ := st H
  rw [guessAt, wrap_map, Functor.map_map, fix_map, fix_map, Layer.run, Env.andThen, fix_bind, en]
  refine Sim.congr (.refl _) (((go_step _ _ e1 e3 f e).bind fun _ => .refl _).map _) ?_
  erw [pure_bind]
  rw [Option.elim, fix_bind, map_bind, wrap_eq, fix_sim, fix_sim, ← bind_pure_comp]
  have h0 : Rel Γ (col := col) H (Reply.of (.key none) k).enc u ({}, false)
      (some (.Ready ⟨x, false, 0#u128, .Empty, .Empty⟩)) :=
    ⟨_, rfl, start_wf hx hA.few, hx.trans hk.2, rfl, nofun, rfl,
      fun j _ => by simp [Table.lookB], fun j _ l => by simp [Table.lookB]⟩
  have main := Sim.sim (good := good) (ε := 0) (w := fun _ => 0)
    (k := fun q s => fix H (wrapH (S.others (M := timed) col.val k) q s))
    (k' := fun q s => fix H ((guessLayer id col).env.serve (guessLayer id col).P (guessLayer id col).C q s))
    (Rel Γ (col := col) H (Reply.of (.key none) k).enc)
    (fun m m' s p e ⟨st, a, b, c⟩ => ⟨st, a, b.mono e, c⟩) ?_ (Cost.zero A) hA.keys hA.small h0
  · refine (sim_know (main.mono (fun _ _ h => h) (by simp)) (bound_support hA.out _ _)).bind0 ?_
    rintro ⟨a, s⟩ ⟨_, _⟩ ⟨⟨rfl, st, rfl, w, -⟩, wr⟩
    rcases a with _ | a
    · exact Sim.pure rfl
    · refine Sim.congr (.refl _) ((congrArg (Eqv · _) (congrArg _ (fix_map ..))).mpr
        (((finish_fix π w _ (out_ok (wr a rfl))).map _).map _)) (Sim.pure ?_)
      exact (result_out a).symm
  · rintro ((q | q) | q) m s p hq h
    iterate 2 exact Sim.pure ⟨rfl, by simpa using h⟩ _
    have sm : Small q := by by_contra c; simp [wBig, c] at hq
    obtain ⟨p, rfl⟩ : ∃ p', p = some p' := h.elim fun _ h => ⟨_, h.1⟩
    refine Sim.mono (ε := 0) ?_ (fun _ _ h => h) (by simp)
    cases q with
    | key src => exact key_sim Γ π k hk src sm h
    | corrupt | upkeep | eval | check =>
      exact keyed_sim Γ π k _ rfl sm (by simpa [Srv.wKey] using h)
    | _ => exact sm.elim

/-- Under every hash function, the servers' answers to `Keyed` calls and to `key none` can be written. -/
def TidyServers (S : Scheme Bytes (RB Bytes Block) ℕ) : Prop := ∀ H, ∃ I : S.Servers → Prop, I {} ∧
  ∀ g t, I t → ∀ o ∈ ((S.servers g t).eval H).support,
    (Keyed g ≠ none ∨ g = .key none → Tidy g o.1) ∧ I o.2

theorem one_sim {A A' : OneAdv timed ℕ}
    (h : ∀ k, Tidy (.key none) k → Sim good Eq 0 (fix H (A k)) (fix H (A' k))) :
    Sim (fun g r => Keyed g ≠ none ∨ g = .key none → Tidy g r) Eq 0 (fix H (one A)) (fix H (one A')) := by
  simp only [one, fix_bind, fix_map, fix_wrap, fix_call]
  refine (Sim.ask _).bind0 ?_
  rintro k _ ⟨rfl, hk⟩
  refine Sim.map (((h k (hk (.inr rfl))).under _ (fun _ => True) ?_ trivial).mono
    (fun _ _ h => by rw [h.1]) le_rfl)
  intro q s _ τ g I hI t ht o ho
  rw [run_map, run_ask] at ho
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  exact ⟨(hI _ _ ht x hx).1 (.inl (by cases q <;> simp [One.srv, Keyed])), trivial, (hI _ _ ht x hx).2⟩

theorem one_le (hT : TidyServers S) {A A' : OneAdv timed ℕ}
    (h : ∀ H k, Tidy (.key none) k → Sim good Eq 0 (fix H (A k)) (fix H (A' k))) :
    S.omuAdv (one A) ≤ S.omuAdv (one A') := by
  choose I h0 hI using hT
  exact (omuAdv_le S I h0 hI fun H => one_sim (h H)).trans_eq (add_zero _)

theorem sim_refl {G α : Type} {RG : G → Type} {good : ∀ g, RG g → Prop} (c : Comp G RG α) :
    Sim good Eq 0 c c := by
  induction c with
  | pure a => exact Sim.pure rfl
  | query q k ih => exact (Sim.ask q).bind0 (k := k) (k' := k) fun _ _ h => h.1 ▸ ih _
  | sample p k ih => exact fun τ g I hI t ht => Lift.bind_same p fun b _ => ih b τ g I hI t ht

theorem timed_pointwise : timed.Pointwise fun _ => True := Pointwise.extend _ _ _ Pointwise.rom

theorem guess_sum (u) [NeZero u] (A : timed.Adv Srv (Srv.Ans ℕ) Forgery) :
    u * S.omuAdv (one (S.guess u A)) ≤ ∑ i : Fin u, S.omuAdv (one (guessAt S i A)) := by
  have e : S.omuAdv (one (S.guess u A)) ≤
      S.omuAdv (M := timed) (coin (PMF.uniformOfFintype (Fin u)) >>= fun i => one (guessAt S i A)) := by
    refine (omuAdv_le S (good := fun _ _ _ => True) (fun _ _ => True) (fun _ => trivial)
      (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) fun H τ g I hI t ht => ?_).trans_eq (add_zero _)
    have : (fix H (one (S.guess u A))).run g t = (fix H (coin (PMF.uniformOfFintype (Fin u)) >>=
        fun i => one (guessAt S i A))).run g t := by
      simp only [one, fix_bind, run_bind, fix_call, run_ask, fix_coin, run_coin, PMF.bind_map]
      exact PMF.bind_comm ..
    rw [this]
    exact sim_refl (good := fun _ _ => True) _ τ g I hI t ht
  have s : ∀ f : Fin u → ℝ≥0∞, Ex (PMF.uniformOfFintype (Fin u)) f * u = ∑ i, f i := fun f => by
    simp only [Ex, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, ← Finset.mul_sum]
    rw [mul_right_comm, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (NeZero.ne u)) (by simp), one_mul]
  rw [← s, mul_comm]
  refine mul_le_mul_left (e.trans_eq ?_) _
  simp only [omuAdv, real]
  exact (congrFun (congrArg DFunLike.coe (run_coin_bind (M := timed) _ _)) true).trans (PMF.bind_apply ..)

/-- **Many keys from one, by programs.** -/
theorem omu_le_guess {u} [NeZero u] (hT : TidyServers S) (cols : Fin u → U128)
    (hc : ∀ i, (cols i).val = i) (π : ∀ i, Priced id (cols i) cs ch cb ce) (Γ : Ground id S) {A}
    (hA : Tame A u) :
    S.omuAdv ((·.getD (0, [], [])) <$> A) ≤ ∑ i, S.omuAdv
      (one fun k => (·.getD ([], [])) <$> (guessLayer id (cols i)).run (fun _ => A) k) := by
  have o : Calls A wOther 0 := hA.small.mono_weight fun q => by
    unfold wBig; split
    · cases q <;> first | exact le_rfl | exact False.elim ‹_›
    · cases q <;> simp [wOther, Srv.wValue, Srv.wSession, Srv.wFinish]
  refine (omu_guess timed_pointwise Γ.fresh (hA.keys.map _) (o.map _)).trans ((guess_sum u _).trans
    (Finset.sum_le_sum fun i _ => one_le hT fun H k hk => ?_))
  rw [← hc i]; exact run_sim Γ (π i) hA k hk

end Sylvanite.Impl.Guess
