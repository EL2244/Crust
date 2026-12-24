import Refine.MoulinBlock.Proof.Through
import Refine.MoulinBlock.Proof.Walked
import Refine.MoulinBlock.Proof.BoxesShape
import Refine.MoulinBlock.Proof.Engine.Join
import Refine.MoulinUnaided.Proof.Engine.Challenge
import Block.Engine.Proof.Witness.Pad
import Moulin.Proof.Engine.FactsCong
/-! # A run of a block up to the loading is a run of the model's party -/
noncomputable section
namespace Refine.MoulinBlock.Met
open Classical Common _root_.Moulin
open Refine.MoulinUnaided.Wire hiding Form
variable [set : Grade] {ε ω : Type} {O : Calls} {E : Engine ε ω} {run : BlockRun ω} {p q : Party (Blocking ε ω)} {x : BlockKept}

/-- The steps of the engine and of the program in such a run, for any engine. -/
theorem trace {tr} (party : p.ch.party) (old : ¬ p.ch.parties.IsNew p.ch.place) (start : p.state.phase = .nonces)
    (th : Through O (blocking O E run) p tr q) (hq : q.state.phase = .load x) :
    ∃ w up key mul prog two com three res fin, tr = [w, up, key, mul] ++ prog ++ [two, com, three, res, fin] ∧
    ∃ t₁ t₂ t₃ f₁ f₂ f₃ f₆ pad e₃ e₄ e₅ e₆ b₃ sh b₆ b₈ y₁ y₂ trp out, ∃ (s s' : MoulinUnaided.Wire.Prep ε) (ch : Chan),
      let m := p.ch.parties.signers.length
      let u := E.upload p.ch.crs p.ch.parties.signers p.ch.place f₁; let k := E.jointKey u.1 up.2 1 f₂ pad
      let sat (y : Party (Blocking ε ω) × Landed) fs d := Came y.1 y.2 ∧ y.1.waiting = withFirst fs d ∧
        y.1.ch.parties = p.ch.parties ∧ y.1.ch.place = p.ch.place
      (∀ f ∈ [f₁, f₂, f₃, f₆], ∃ i, up.1.state.coins.stream O .early "engine" i [] = .ok f) ∧
      (toss O up.1.ch.sid up.2 0 0 key.2 0 1 = .ok t₁ ∧ toss O up.1.ch.sid up.2 0 1 two.2 0 2 = .ok t₂ ∧
        toss O up.1.ch.sid up.2 0 2 three.2 0 3 = .ok t₃) ∧
      (E.multiply k.1 key.2 1 t₁ f₃ = .ok (e₃, b₃, sh) ∧ E.projected e₃ mul.2 0 = .ok e₄ ∧ E.commit e₄ t₂ out.2 f₆ = .ok (e₅, b₆) ∧
        E.respond e₅ com.2 0 t₃ = .ok (e₆, b₈) ∧ E.check e₆ res.2 0 = .ok ()) ∧
      (sat up ([commitments 3 .signers .signers] ++ E.fields .upload m) (y₁ :: u.2.1) ∧
        sat key ([tossing' 1 .signers .signers] ++ E.fields .jointKey m) (y₂ :: k.2) ∧ sat mul ([] ++ E.fields .multiply m) b₃ ∧
        sat com (E.fields .commit m) b₆ ∧ sat res (E.fields .respond m) b₈) ∧
      (s.products = sh ∧ s.takeProducts E ch mul.2 0 = .ok s' ∧ ch.party ∧ ch.parties = p.ch.parties ∧ ch.place = p.ch.place) ∧
      Goes (run t₁ (some (u.2.2, s'.products, decide (p.ch.place = 0))) (mul.2.values P 0)) trp out ∧
      List.Forall₂ (fun y v => ∃ ch : Chan, y.1.ch = ch.sent ∧ y.1.waiting = MoulinUnaided.Wire.Prep.opening O ch v) prog (trp.map (·.1)) ∧
      prog.map (·.2.values P 0) = trp.map (·.2) ∧ x.2 = out.1.2 ∧ fin.1.state.loadedShares O (fin.1.ch.absorb O fin.2) out.1 = .ok x.1 := by
  obtain ⟨l₀, _, r, s, rfl, -, e, th⟩ := adv th hq (by rw [start]; nofun)
  generalize hc : stepped O p l₀ = c₁ at e th
  have at₁ : c₁.parties = p.ch.parties ∧ c₁.place = p.ch.place ∧ c₁.party = true ∧ c₁.task = none ∧ c₁.crs = p.ch.crs := by
    rw [← hc, stepped, if_pos (by rw [start])]
    unfold Chan.absorb
    cases p.ch.task <;> exact ⟨rfl, rfl, party, rfl, rfl⟩
  obtain ⟨a1, a2, a3, a4, a6⟩ := at₁
  have on₁ : On c₁ c₁.sent := ⟨rfl, rfl, a3, rfl, a4⟩
  simp only [Blocking.next, start, a3, if_true] at e
  obtain ⟨c, -, e⟩ := bound e
  obtain ⟨⟨p₁, d₁⟩, e₁, e⟩ := bound e
  cases e
  obtain ⟨⟨y₁, rnds⟩, -, e₁⟩ := bound e₁
  obtain ⟨f₁, h₁, e₁⟩ := bound e₁
  cases e₁
  -- the upload
  obtain ⟨l₁, _, r, s, rfl, came₁, e, th⟩ := adv th hq nofun
  obtain ⟨n₁, on₂⟩ := on₁.next (O := O) l₁
  simp only [Blocking.next, stepped, Bool.false_eq_true, if_false, n₁.party, if_true] at e th
  obtain ⟨⟨p₂, d₂⟩, e₂, e⟩ := bound e
  cases e
  obtain ⟨_, d, e₂⟩ := bound e₂
  cases d
  obtain ⟨f₂, k₂, e₂⟩ := bound e₂
  cases e₂
  -- the key
  obtain ⟨l₂, _, r, s, rfl, came₂, e, th⟩ := adv th hq nofun
  obtain ⟨n₂, on₃⟩ := on₂.next (O := O) l₂
  simp only [Blocking.next, stepped, Bool.false_eq_true, if_false, n₂.party, if_true] at e th
  obtain ⟨t₁, h₂, e⟩ := bound e
  obtain ⟨⟨p₃, d₃⟩, e₃, e⟩ := bound e
  cases e
  obtain ⟨t, h₂', e₃⟩ := bound e₃
  obtain rfl : t₁ = t := Except.ok.inj (h₂.symm.trans h₂')
  obtain ⟨_, d, e₃⟩ := bound e₃
  cases d
  obtain ⟨f₃, k₃, e₃⟩ := bound e₃
  obtain ⟨⟨g₃, b₃, sh⟩, m₃, e₃⟩ := bound e₃
  cases e₃
  -- the products
  obtain ⟨l₃, _, r, s, rfl, came₃, e, th⟩ := adv th hq nofun
  obtain ⟨n₃, -⟩ := on₃.next (O := O) l₃
  simp only [Blocking.next, stepped, Bool.false_eq_true, if_false, n₃.party, if_true] at e th
  obtain ⟨s', took, e⟩ := bound e
  have took' := took
  rw [MoulinUnaided.Wire.Prep.takeProducts, if_pos n₃.party] at took'
  obtain ⟨_, d, took'⟩ := bound took'
  cases d
  obtain ⟨g₄, m₄, took'⟩ := bound took'
  have es := (Except.ok.inj took').symm
  obtain ⟨prog, rest, trp, out, p₅, rfl, go, sent, got, th, on₅, st₅⟩ := walks (by rw [a1, a2]; exact old) hq _ _ _ _ _ _ _ n₃ e th
  -- the final check
  obtain ⟨l₅, _, r, s, rfl, -, e, th⟩ := adv th hq (by rw [st₅]; nofun)
  obtain ⟨n₅, on₆⟩ := on₅.next (O := O) l₅
  simp only [Blocking.next, stepped, st₅, es, Blocking.final, MoulinUnaided.Wire.Prep.finalCheck, Bool.false_eq_true, if_false, n₅.party, if_true,
    Nat.reduceAdd, Nat.reduceEqDiff] at e th
  obtain ⟨_, e₅, e⟩ := bound e
  obtain ⟨t₂, h₅, e₅⟩ := bound e₅
  obtain ⟨_, d, e₅⟩ := bound e₅
  cases d
  obtain ⟨f₆, k₆, e₅⟩ := bound e₅
  obtain ⟨⟨g₅, b₆⟩, m₅, e₅⟩ := bound e₅
  cases e₅; cases e
  obtain ⟨l₆, _, r, s, rfl, came₆, e, th⟩ := adv th hq nofun
  obtain ⟨n₆, on₇⟩ := on₆.next (O := O) l₆
  simp only [Blocking.next, stepped, Blocking.final, MoulinUnaided.Wire.Prep.finalCheck, Bool.false_eq_true, if_false, n₆.party, if_true,
    Nat.reduceAdd, Nat.reduceEqDiff, not_true] at e th
  cases e
  obtain ⟨l₇, _, r, s, rfl, -, e, th⟩ := adv th hq nofun
  obtain ⟨n₇, on₈⟩ := on₇.next (O := O) l₇
  simp only [Blocking.next, stepped, Blocking.final, MoulinUnaided.Wire.Prep.finalCheck, Bool.false_eq_true, if_false, n₇.party, if_true,
    Nat.reduceAdd, Nat.reduceEqDiff, not_true] at e th
  obtain ⟨_, e₇, e⟩ := bound e
  obtain ⟨t₃, h₇, e₇⟩ := bound e₇
  obtain ⟨_, d, e₇⟩ := bound e₇
  cases d
  obtain ⟨_, d, e₇⟩ := bound e₇
  cases d
  obtain ⟨⟨g₆, b₈⟩, m₆, e₇⟩ := bound e₇
  cases e₇; cases e
  obtain ⟨l₈, _, r, s, rfl, came₈, e, th⟩ := adv th hq nofun
  obtain ⟨n₈, on₉⟩ := on₈.next (O := O) l₈
  simp only [Blocking.next, stepped, Blocking.final, MoulinUnaided.Wire.Prep.finalCheck, Bool.false_eq_true, if_false, n₈.party, if_true,
    Nat.reduceAdd, Nat.reduceEqDiff, not_true] at e th
  obtain ⟨_, e₈, e⟩ := bound e
  obtain ⟨_, d, e₈⟩ := bound e₈
  cases d
  obtain ⟨_, m₈, e₈⟩ := bound e₈
  cases e₈; cases e
  obtain ⟨l₉, _, r, s, rfl, -, e, th⟩ := adv th hq nofun
  obtain ⟨n₉, -⟩ := on₉.next (O := O) l₉
  simp only [Blocking.next, stepped, Blocking.final, Blocking.load, Bool.false_eq_true, if_false, n₉.party, if_true, Nat.reduceAdd] at e th
  obtain ⟨me, h₉, e⟩ := bound e
  cases e
  obtain rfl := (late th hq).2 _ rfl
  cases th
  cases hq
  rw [← a1, ← a2, ← a6]
  have go := go
  rw [n₃.place, es] at go
  exact ⟨_, _, _, _, prog, _, _, _, _, _, rfl, t₁, t₂, t₃, f₁, f₂, f₃, f₆, _, g₃, g₄, g₅, g₆, _, sh, _, _, y₁, _, trp, out, _, s', _,
    by simp only [List.forall_mem_cons]; exact ⟨⟨_, h₁⟩, ⟨_, k₂⟩, ⟨_, k₃⟩, ⟨_, k₆⟩, nofun⟩, ⟨n₂.sid ▸ h₂, n₅.sid ▸ h₅, n₇.sid ▸ h₇⟩, ⟨m₃, m₄, m₅, m₆, m₈⟩, ⟨⟨came₁, rfl, rfl, rfl⟩,
      ⟨came₂, congrArg (fun c : Parties => withFirst (_ ++ E.fields _ c.signers.length) _) n₁.parties, on₂.1, on₂.2⟩,
      ⟨came₃, congrArg (fun c : Parties => withFirst (_ ++ E.fields _ c.signers.length) _) n₂.parties, on₃.1, on₃.2⟩,
      ⟨came₆, congrArg (fun c : Parties => withFirst (E.fields _ c.signers.length) _) n₅.parties, on₆.1, on₆.2⟩,
      ⟨came₈, congrArg (fun c : Parties => withFirst (E.fields _ c.signers.length) _) n₇.parties, on₈.1, on₈.2⟩⟩,
    ⟨rfl, took, n₃.party, n₃.1, n₃.2⟩, es ▸ go, sent, got, rfl, h₉⟩
open _root_.MoulinBlock.Engine (Setup Scene Got Sent Kept Cell Form Var Coins)
open Refine.MoulinUnaided.Engine (slotted)
set_option maxRecDepth 4000
open _root_.Block.Joined.Layout (Kind placing)
omit set in
theorem slotted_at {m : ℕ} (f : Fin m → Cell → Fp) (k : Fin m) (c : Cell) : ∀ n, k.val < n → (slotted n f).getD (16384 * k.val + c.val) 0 = f k c
  | n + 1, h => by
    have := c.2
    rw [slotted, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← slotted]
    rcases (Nat.lt_succ_iff.1 h).eq_or_lt with e | lt
    · rw [List.getD_append_right _ _ _ _ (by rw [MoulinUnaided.Met.slotted_len]; omega), MoulinUnaided.Met.slotted_len, ← e, Nat.add_sub_cancel_left,
        List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact this), List.getElem_ofFn, Moulin.Engine.nth, dif_pos k.2]
    · rw [List.getD_append _ _ _ _ (by rw [MoulinUnaided.Met.slotted_len]; omega), slotted_at f k c n lt]
omit set in
theorem pad_named {G : Setup} (H j) (s : Engine.Held G) (l a f z) :
    ∃ v, s.jointKey H j l a f z = s.jointKey H j l a f (Moulin.Engine.co (_root_.MoulinBlock.Engine.padOf v)) := by
  obtain ⟨v, e⟩ := _root_.MoulinBlock.Engine.Witness.padOf_onto (Moulin.Engine.poly 1 z)
  refine ⟨v, ?_⟩
  have same (y) : Moulin.Engine.cut 41 (y + Moulin.Engine.poly 1 z) = Moulin.Engine.cut 41 (y + Moulin.Engine.pos _ (Moulin.Engine.poly 1 z)) :=
    Moulin.Engine.cut_congr 41 ((Moulin.Engine.Cong.refl _ y).add (Moulin.Engine.cong_pos _ _).symm)
  simp only [Engine.Held.jointKey, MoulinUnaided.Engine.poly_co, e, same]
theorem own_at {y : Party (Blocking ε ω) × Landed} {fs d i f} (c : Came y.1 y.2) (w : y.1.waiting = withFirst fs d)
    (old : ¬ y.1.ch.parties.IsNew y.1.ch.place) (hf : fs[i]? = some (MoulinUnaided.Engine.field .listed f)) (lt : i < d.length) :
    y.2.entry i y.1.ch.place = d.getD i [] := by
  rw [c.own i (MoulinUnaided.Engine.field .listed f) (by rw [w]; exact hf) trivial (List.mem_range.2 (not_le.1 old)) (.inl old), w]
  exact List.getD_append _ _ _ _ lt
omit set in
theorem Sits.same {G : Setup} {D E : Scene G} {j σ} (S : Sits D j σ) (t : E.t = D.t) (L : E.L = D.L) : Sits E j σ :=
  ⟨L ▸ S.layout, by unfold Engine.signers Scene.T; rw [t]; exact S.signers, by unfold Engine.signers; rw [t]; exact S.place⟩
omit set in
theorem early {G : Setup} (H j) (D : Scene G) (f l a f' z) : let s := ((Engine.Held.upload H j f D).1.jointKey H j l a f' z).1
    s.D.t = D.t ∧ s.D.L = D.L := by
  simp only [Engine.Held.upload, Engine.Held.jointKey, Engine.took, and_self]
omit set in
theorem same_reads {G : Setup} {E D : Scene G} (ht : E.t = D.t) (hL : E.L = D.L) :
    Engine.coin1 E = Engine.coin1 D ∧ Engine.projectionsIn E = Engine.projectionsIn D ∧ lane E = lane D := by
  obtain ⟨s, t, L, V, c1, c2, n⟩ := E
  obtain ⟨s', t', L', V', c1', c2', n'⟩ := D
  cases ht; cases hL; exact ⟨rfl, rfl, rfl⟩
omit set in
theorem fresh_eq {G : Setup} (H j) (D : Scene G) (f) : (Engine.Held.upload H j f D).2.2 =
    slotted D.L.cts fun k => Moulin.Engine.cell (D.phase (Engine.drawnOf H (f.first 64) j 0) k) := by
  simp only [Engine.Held.upload]
omit set in
theorem sends_one {r : Round} {fs y d e} (h : r = withFirst fs (y :: d)) (b : d = e) : e <+: r.data.drop 1 := by
  subst h b; exact ⟨_, rfl⟩
omit set in
theorem sends_all {r : Round} {fs d e} (h : r = withFirst fs d) (b : d = e) : e <+: r.data.drop 0 := by
  subst h b; exact ⟨_, rfl⟩
omit set in
theorem sent_pr {G : Setup} (D : Scene G) (j m pr e) (h : e ≠ .multiply) : Engine.sent D j m 0 e = Engine.sent D j m pr e := by
  cases e <;> first | exact absurd rfl h | simp only [Engine.sent]
omit set in
theorem lattice_up {G : Setup} (H j) (D : Scene G) (a b c S i f) : ((Engine.lattice H j D a b).upload c S i f).2.1 =
    Engine.sent { D with s := Engine.strOf H c } j (Scene.first { D with s := Engine.strOf H c } (Engine.drawnOf H (f.first 64) j 0)) 0 .upload := rfl
omit set in
theorem keeps {G : Setup} {H j} {s s₃ s₄ s₅ s₆ : Engine.Held G} {l a t f b sh l' a' t' f' w b' l₆ a₆ t₆ b₈}
    (h₃ : s.multiply H j l a t f = .ok (s₃, b, sh)) (h₄ : s₃.projected l' a' = .ok s₄) (h₅ : s₄.commit H j t' f' w = .ok (s₅, b'))
    (h₆ : s₅.respond H j l₆ a₆ t₆ = .ok (s₆, b₈)) :
    s₃.D.t = s.D.t ∧ s₃.D.L = s.D.L ∧ s₃.D.c1 = Engine.coin1 s.D (t.stream H) ∧ s₄.pr = Engine.projectionsIn s₃.D l' a' ∧
      s₅.D = { s₃.D with c2 := (MoulinUnaided.Engine.linkWeights (t'.stream H), 0), lane := fun i => w (t'.stream H (12 + i) 0) } ∧
      s₆.γ = MoulinUnaided.Engine.challengeOf (t₆.stream H 0 0) := by
  obtain ⟨_, -, h₃⟩ := bound h₃; obtain ⟨_, -, h₃⟩ := bound h₃; obtain ⟨_, -, h₄⟩ := bound h₄
  obtain ⟨_, -, h₅⟩ := bound h₅; obtain ⟨_, -, h₆⟩ := bound h₆
  cases h₃; cases h₄; cases h₅; cases h₆
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
attribute [local irreducible] Kind.cts Kind.pairs shownSlots in
omit set in
theorem composed : Composed := by
  intro set G D₀ j σ O p q tr x S L party sg pl start th hq D
  have S' : Sits D j σ := S.same rfl rfl
  obtain ⟨lt, at'⟩ := List.getElem?_eq_some_iff.1 S.place
  have len : σ.signers.length = (Engine.signers D₀).length := by rw [S.signers.1, List.length_map]
  have old : ¬ p.ch.parties.IsNew p.ch.place := by rw [Parties.IsNew, sg, pl, len]; omega
  have idx : (Engine.signers D).idxOf j = p.ch.place := by
    rw [pl, ← at']; exact (Finset.sort_nodup _ _).idxOf_getElem _ _
  obtain ⟨w, up, key, mul, prog, two, com, three, res, fin, rfl, t₁, t₂, t₃, f₁, f₂, f₃, f₆, pad, s₃, s₄, s₅, s₆, b₃, sh, b₆, b₈, y₁, y₂,
    trp, out, s, s', ch, fs, toss, ⟨m₃, m₄, m₅, m₆, m₈⟩, ⟨a₁, a₂, a₃, a₆, a₈⟩, ⟨rfl, took, cp, cs, cl⟩, go, sent, got, fin₁, fin₂⟩ :=
    trace party old start th hq
  refine ⟨w, up, key, mul, prog, two, com, three, res, fin, rfl, ?_⟩
  let s₁ := Engine.Held.upload O j f₁ D
  obtain ⟨v, hv⟩ := pad_named O j s₁.1 up.2 1 f₂ (MoulinUnaided.Engine.padOf pad)
  replace m₃ : (s₁.1.jointKey O j up.2 1 f₂ _).1.multiply O j key.2 1 t₁ f₃ = _ := m₃
  replace a₂ : _ ∧ key.1.waiting = withFirst _ (y₂ :: (s₁.1.jointKey O j up.2 1 f₂ _).2) ∧ _ := a₂
  rw [hv] at m₃ a₂
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := keeps m₃ m₄ m₅ m₆
  have was := early O j D f₁ up.2 1 f₂ (Moulin.Engine.co (_root_.MoulinBlock.Engine.padOf v))
  rw [(same_reads was.1 was.2).1] at k3
  replace k1 : s₃.D.t = D.t := k1.trans was.1
  replace k2 : s₃.D.L = D.L := k2.trans was.2
  obtain ⟨-, e2, e3⟩ := same_reads k1 k2
  rw [e2] at k4
  have S₃ : Sits s₃.D j σ := S'.same k1 k2
  obtain ⟨c₃, hc₃⟩ := MoulinUnaided.Engine.challenges (t₃.stream O 0 0)
  let y := readMod P (mul.2.own.getD 0 [])
  let places := held σ.place σ.signers.length
  let blank (b : _root_.MoulinBlock.Engine.Body G) (h : Fin 728 → Cell → Fp) (c : Coins G) : Got G := ⟨b, h, 0, c, 0, none⟩
  let r (c : Coins G) : ℕ → Got G
    | 1 => blank { ring := Engine.got D up.2 1 .upload } v default
    | 2 => blank { ring := Engine.got D key.2 1 .jointKey } 0 (s₃.D.c1, default)
    | 3 => blank { ring := s₃.D.V, pr := s₄.pr, cells := Runs.cells (mul.2.values P 0) }
        (fun n c => y.getD (places.idxOf (16384 * n.val + c.val)) 0) default
    | 5 => blank {} 0 c
    | 6 => blank { ring := Engine.got D com.2 0 .commit } 0 default
    | 7 => blank {} 0 ((default : Coins G).1, (default : Coins G).2.1, c₃)
    | _ => blank { ring := Engine.got D res.2 0 .respond } 0 default
  let f : ℕ → Stream | 1 => f₁ | 2 => f₂ | 3 => f₃ | _ => f₆
  let t : ℕ → MoulinUnaided.Wire.Coin | 1 => t₁ | 2 => t₂ | _ => t₃
  let l : ℕ → Landed | 1 => up.2 | 2 => key.2 | 3 => mul.2 | 6 => com.2 | _ => res.2
  let a : ℕ → ℕ | 1 => 1 | 2 => 1 | _ => 0
  let b : ℕ → List Bytes
    | 1 => s₁.2.1 | 2 => (s₁.1.jointKey O j up.2 1 f₂ (Moulin.Engine.co (_root_.MoulinBlock.Engine.padOf v))).2 | 3 => b₃ | 6 => b₆ | _ => b₈
  have long₆ : 36 < b₆.length := by
    obtain ⟨_, -, e⟩ := bound m₅; cases e; simp [Engine.sent]
  have long₈ : 0 < b₈.length := by
    obtain ⟨_, -, e⟩ := bound m₆; cases e; simp [Engine.sent]
  have ran (c) : Engine.Ran O j D f l a t (r c) out.2 s₃ s₅ b s.products :=
    ⟨by show D₀.L.block = true; rw [L]; rfl, fun _ _ => MoulinUnaided.Engine.in_elem (.inr (.inl rfl)) _ _, rfl, rfl, s₄, s₆, m₃, m₄, m₅, m₆, m₈,
      by rw [idx, ← a₁.2.2.2]; exact own_at (i := 1) a₁.1 a₁.2.1 (by rw [a₁.2.2.1, a₁.2.2.2]; exact old) rfl (by simp [lattice_up, Engine.sent]),
      by rw [idx, ← a₆.2.2.2]; exact own_at (i := 36) a₆.1 a₆.2.1 (by rw [a₆.2.2.1, a₆.2.2.2]; exact old) rfl long₆,
      by rw [idx, ← a₈.2.2.2]; exact own_at (i := 0) a₈.1 a₈.2.1 (by rw [a₈.2.2.1, a₈.2.2.2]; exact old) rfl long₈,
      rfl, rfl, rfl, rfl, rfl, rfl, hc₃.symm.trans k6.symm, rfl⟩
  let cells := Runs.cells (mul.2.values P 0)
  have cts : D.L.cts = Kind.block.cts := by show D₀.L.cts = _; rw [L]; rfl
  have prs : D.L.pairs.length = Kind.block.pairs.length := by show D₀.L.pairs.length = _; rw [L]; exact List.length_map _
  have hy : y.length = places.length := by
    obtain ⟨z, hz⟩ := a₃.1.form
    rw [a₃.2.1, a₃.2.2.1, a₃.2.2.2] at hz
    refine own_len (f := MoulinUnaided.Engine.field _ _) ?_ hz
    have lt' : σ.place < σ.signers.length := len ▸ lt
    simp only [Field.own, MoulinUnaided.Engine.field, Parties.places, sg, pl, List.mem_range, lt', if_true]
    rw [List.getD_eq_getElem _ _ (by simpa using lt'), List.getElem_map, List.getElem_range]
  obtain ⟨-, τ, m, t1, t2, b1, b2, b3, b6, b8, path⟩ := Engine.on_path G O j D f l a t (r default) out.2 s₃ s₅ b s.products (ran default)
  have hs : s.products.length = 16384 * Kind.block.pairs.length := by rw [t2, MoulinUnaided.Met.slotted_len, prs]
  have agree (z) (hz : Inside .block z) :
      τ z = (s₁.2.2 ++ s'.products).getD (place .block z) 0 := by
    have l₁ : s₁.2.2.length = 16384 * Kind.block.cts := (MoulinUnaided.Met.slotted_len ..).trans (by rw [cts])
    rcases z with ⟨k, n⟩ | ⟨k, n⟩
    · have := n.2
      have hz : k.val < Kind.block.cts := hz
      rw [place, List.getD_append _ _ _ _ (by rw [l₁]; dsimp only; omega), t1]
      rw [fresh_eq, slotted_at _ k n _ (cts ▸ hz), show f 1 = f₁ from rfl]
    · have hz : k.val < Kind.block.pairs.length := hz
      rw [place, List.getD_append_right _ _ _ _ (by rw [l₁]; dsimp only; omega), l₁,
        show 16384 * (Kind.block.cts + (k, n).1.val) + (k, n).2.val - 16384 * Kind.block.cts = 16384 * k.val + n.val by dsimp only; omega,
        handed G s₃.D j σ _ ch s s' mul.2 0 (r default 3) S₃ rfl cp (cl.trans pl) (cs ▸ sg) hs hy (fun _ _ => rfl) took k n hz,
        t2, slotted_at _ k n _ (prs ▸ hz), sub_add_cancel]
  let rs : List (Got G) := trp.map fun z => blank { vals := z.2 } 0 default
  have hrs : rs.map (·.body.vals) = trp.map (·.2) := by simp only [rs, List.map_map]; rfl
  rw [pl] at go
  have signs : s₃.D.c1.2 = signsIn O t₁ := by rw [k3]; exact lanes.2.1 G D O t₁
  obtain ⟨o, h, seen, ms, e₀, hms, few, shows⟩ := walked G s₃.D j σ O t₁ s₁.2.2 s'.products (mul.2.values P 0) τ 0 0 _ read trp out S₃
    (k2.trans L) signs agree go rs hrs
  let n := (shownSlots .block).length
  let wt (i : Fin 3) := let u := Moulin.Engine.nth (filled P (n + seen.length) (t₂.stream O (12 + i) 0))
    Sum.elim (fun z => u ((shownSlots .block).idxOf z)) fun i : Fin 8388608 => u (n + i)
  let c : Coins G := ((default : Coins G).1, (MoulinUnaided.Engine.linkWeights (t₂.stream O), wt), (default : Coins G).2.2)
  have weights (i : Fin 3) : lane s₃.D (wt i) cells seen = read (first .block cells ++ seen) (t₂.stream O (12 + i) 0) :=
    (lanes.2.2 G s₃.D j σ cells seen _ S₃ few).symm
  let k : Kept G := ⟨τ, 0, some o, h, cells, seen, 0, s₃.D.c1.2⟩
  let n₅ : Sent G := { echo := some .two, coin := some c }
  have between : Engine.Between j (r default) s₃ s₅ τ (ms.zip rs ++ [(n₅, r c 5)]) k := by
    refine ⟨wt, ?_⟩
    rw [lanes.1]
    refine Engine.Path.step shows (Engine.tossed c (Engine.Path.step (t := [_]) (t' := []) (a := c) (.send _ (.ret _)) ?_))
    have e : ({ s₅.D with c2 := (s₅.D.c2.1, wt) } : Scene G) = { s₃.D with c2 := c.2.1, lane := fun i => lane s₃.D (wt i) cells seen } := by
      rw [k5, e₀, funext weights]
    rw [e]
    exact .ret _
  subst e₀
  refine ⟨t, f, fun i => if i = 5 then n₅ else m i, r c, ms, rs, k, o, ?_, toss.1, toss.2.1, toss.2.2, path _ _ between,
    ⟨?_, ?_, ?_, ?_, ?_, List.forall₂_map_right_iff.1 (hms ▸ sent)⟩,
    ⟨rfl, rfl, k3, rfl, k4, fun _ _ => rfl, hrs.trans got.symm, rfl, fun i => e3 ▸ weights i, rfl, hc₃.symm, rfl⟩,
    rfl, signs, fin₁, fin₂⟩
  · simp only [List.forall_mem_cons] at fs ⊢
    exact ⟨fs.1, fs.2.1, fs.2.2.1, fs.2.2.2.1, nofun⟩
  · exact sends_one a₁.2.1 (b1.trans (sent_pr _ _ _ _ _ nofun))
  · exact sends_one a₂.2.1 (b2.trans (sent_pr _ _ _ _ _ nofun))
  · exact sends_all a₃.2.1 b3
  · exact sends_all a₆.2.1 (b6.trans (sent_pr _ _ _ _ _ nofun))
  · exact sends_all a₈.2.1 (b8.trans (sent_pr _ _ _ _ _ nofun))
end Refine.MoulinBlock.Met
