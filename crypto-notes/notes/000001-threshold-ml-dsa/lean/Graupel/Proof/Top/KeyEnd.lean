import Graupel.Proof.Gauss.Core.Key
import Graupel.Proof.Gauss.Core.SisKeep
import Graupel.Proof.Top.KeyLoop
import Graupel.Statement.Reductions.Forger
open Common Common.Hop Common.Stock Graupel.Proof.Hops Graupel.Proof.Sign Graupel.Rejection
/-! # Graupel: from the simulated game to key-only forgery -/
noncomputable section
namespace Graupel.Key
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.Proof.Sign
open Graupel.Proof.Games
open Common (Gains)
open Common.Hop (Seen reads)
open Graupel.Proof.Hops.Core (muOf highOf pure_le support_fixed avg_add)
open Common (length_take64 length_take48)
open Common (World Env accepts weight)
open scoped ENNReal
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood
variable {Q Q' α β σ κ : Type} {R : Q → Type} {R' : Q' → Type} (C : Caps) (E : Engine)

/-- The output holds at most 55 hints. -/
def Hinted (o : Output) : Prop := ∀ f ∈ o, weight f.2.h ≤ 55
theorem length_w1Encode (w) : (w1Encode w).length = 768 := by simp only [w1Encode_form, bitPack, List.length_ofFn]
theorem length_encode (pk : PK) : pk.encode.length = 1952 := by
  simp only [PK.encode_form, bitPack, List.length_append, List.length_ofFn]

/-! ## Runs -/
theorem serve_keeps (g : (x : Q') → R' x) {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {J : σ → Prop} {P : α → Prop}
    (step : ∀ x s, J s → ∀ r ∈ (fixed g (h x s)).support, J r.2) {p : Prog Q R α} (l : Leaves P p) (s : σ) (j : J s) :
    ∀ r ∈ (fixed g (p.serve h s)).support, P r.1 ∧ J r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨l, j⟩
  | draw q k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (l b) s j r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 ((fixed_bind g (h x s) _) ▸ hr)
    exact ih b.1 (l _) b.2 (step x s j b hb) r hr
theorem serve_carry (h : κ → (x : Q) → σ → Prog Q' R' (R x × σ)) (k : κ) (p : Prog Q R α) (s : σ) :
    p.serve (fun x (s : κ × σ) => (fun r => (r.1, s.1, r.2)) <$> h s.1 x s.2) (k, s) =
      (fun r => (r.1, k, r.2)) <$> p.serve (h k) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    refine (bind_map_left (m := Prog Q' R') ..).trans (Eq.trans ?_ (_root_.map_bind (m := Prog Q' R') ..).symm)
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem run_noting (k : Proof.Sign.Plain) (last : α → Tries E.Block × Cover → Mixed β) (p) (s : Noted E) :
    run (Proof.Sign.simulated C E outer k) C k.pk last p s.1 = p.serve (noting C E k) s >>= fun r => last r.1 r.2.1 := by
  unfold run
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    refine (LawfulMonad.bind_assoc (m := Mixed) ..).trans (Eq.trans ?_ (LawfulMonad.bind_assoc (m := Mixed) ..).symm)
    refine Eq.trans ?_ (bind_map_left (m := Mixed) ..).symm
    exact congrArg _ (funext fun r => ih r.1 (r.2, _))
theorem serve_cases {Z γ ρ : Type} {V : Z → Type} (c : Code R V β γ ρ σ) (pk x) (t : Tries β) (s : σ) :
    Leaves (fun r => r.2.1.mus = t.mus) (c.serve C pk x (t, s)) ∨
      ∃ y b m, x = .use (.moment y) ∧ Ready C y t b ∧ y.m = some m := by
  rcases x with z | x | x | x
  · exact .inl (leaves_map _ fun _ => rfl)
  · rw [serve_more]; exact .inl (leaves_map _ fun r => by cases r <;> rfl)
  · by_cases h : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ _ _ _ (not_exists.1 h)]; exact .inl rfl
    obtain ⟨b, h⟩ := h
    cases m : x.m with
    | none => rw [serve_split _ _ _ _ h m]; exact .inl (leaves_map _ fun _ => rfl)
    | some m' => exact .inr ⟨x, b, m', rfl, h, m⟩
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    · obtain ⟨n, a, z, h⟩ := h; rw [serve_lock _ _ _ _ h]; exact .inl (leaves_map _ fun _ => rfl)
    · rw [serve_locked _ _ _ _ fun n a z e => h ⟨n, a, z, e⟩]; exact .inl rfl

/-! ## Under one fixed function in place of the hash -/
variable (g : (z : Bytes ⊕ Proof.Sign.Inner) → Both z) (pk : PK)
def hashOf (y : Bytes) : Out := g (.inl y)
def tr : Bytes := take 64 (hashOf g pk.encode)
/-- Written cells begin with a listed μ, and tr is listed only as the true μ of a noted message. -/
def Tidy (s : Noted E) : Prop := Solving E s.1 ∧ (tr g pk ∈ s.1.1.mus → ∃ m ∈ s.2, muOf (hashOf g) pk m = tr g pk)
variable {E} {s : Tries E.Block × Cover}
theorem free {y} (e : s.2 y = none) : seen (inside g) s.2 y = hashOf g y := by rw [seen, e]; rfl
theorem off (h : Solving E s) {y : Bytes} (l : y.length ≠ 832) : seen (inside g) s.2 y = hashOf g y :=
  free g (by_contra fun c => by
    obtain ⟨m, -, a, w, rfl⟩ := h _ c
    exact l (by rw [List.length_append, a, length_w1Encode]))
theorem apart (h : Solving E s) {mu y : Bytes} (l : mu.length = 64) (n : mu ∉ s.1.mus) :
    seen (inside g) s.2 (mu ++ y) = hashOf g (mu ++ y) :=
  free g (by_contra fun c => n (by
    obtain ⟨m, u, a, w, e⟩ := h _ c
    exact (List.append_inj e (l.trans a.symm)).1 ▸ u))
theorem mu_free (h : Solving E s) (n : tr g pk ∉ s.1.mus) (m) : muOf (seen (inside g) s.2) pk m = muOf (hashOf g) pk m := by
  unfold muOf
  rw [off g h (y := pk.encode) (by rw [length_encode]; decide)]
  exact congrArg _ (apart g h (length_take64 _) n)
variable (E)
theorem noting_tidy (k : Proof.Sign.Plain) (x) (s : Noted E) (h : Tidy E g k.pk s) :
    ∀ r ∈ (fixed g (noting C E k x s)).support, Tidy E g k.pk r.2 := by
  obtain ⟨⟨t, s⟩, l⟩ := s
  intro r hr
  rw [noting, fixed_map, PMF.mem_support_map_iff] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  refine ⟨(support_fixed g (serve_grows (simulated_writes C E outer k) C k.pk x (t, s)) r hr).solving C E h.1, fun u => ?_⟩
  have old (u : tr g k.pk ∈ t.mus) (c : Prop) [Decidable c] (l' : List Bytes) :
      ∃ m ∈ (if c then l' ++ l else l), muOf (hashOf g) k.pk m = tr g k.pk := by
    obtain ⟨m, a, b⟩ := h.2 u
    exact ⟨m, by split_ifs; exacts [List.mem_append_right _ a, a], b⟩
  rcases serve_cases C (Proof.Sign.simulated C E outer k) k.pk x t s with c | ⟨y, b, m, rfl, ready, e⟩
  · exact old (support_fixed g c r hr ▸ u) _ _
  by_cases n : tr g k.pk ∈ t.mus
  · exact old n _ _
  rw [serve_opens _ C _ _ ready e, yields_digest (hash := (Proof.Sign.simulated C E outer k).hash s)
    (yields_read (yields_outer g) s) k.pk m, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨z, -, hr⟩ := hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  refine ⟨m, ?_, ?_⟩
  · exact (if_pos rfl).symm ▸ List.mem_append_left _ (by simp only [named, e, Option.toList, List.mem_singleton])
  · exact (mu_free g k.pk h.1 n m).symm.trans ((List.mem_cons.1 u).resolve_right n).symm
theorem fixed_lift (p : Common.P α) : fixed g (lift p) = fixed (V := fun _ => Out) (hashOf g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask y k ih => exact ih _
theorem fixed_reads (l : List (Bytes ⊕ Proof.Sign.Inner)) : fixed g (reads l) = .pure (l.map fun z => ⟨z, g z⟩) := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [reads, fixed, fixed_map, ih, PMF.pure_map]; rfl
def spare : Bytes × Sig := ([], ⟨[], 0, fun _ => false⟩)
/-- The stock verifier under the true hash. -/
def accepting (o : Output) : Mixed Bool :=
  lift ((fun b : Prop => decide b) <$> accepts (M := Common.P) call 55 pk (o.getD spare).1 (o.getD spare).2)
theorem fixed_accepting (f : Bytes × Sig) :
    fixed g (accepting pk (some f)) = .pure (decide (Valid (hashOf g) pk f ∧ weight f.2.h ≤ 55)) := by
  have y : Yields (fixed (V := fun _ => Out) (hashOf g) : Common.P Bool → _) (verify (M := Common.P) call pk f.1 f.2) (Valid (hashOf g) pk f) :=
    yields_verify (Yields.call (V := fun _ => Out) (hashOf g)) pk f.1 f.2
  rw [accepting, fixed_lift, accepts, _root_.map_bind]
  exact (y _).trans (congrArg PMF.pure (decide_eq_decide.2 Iff.rfl))
theorem last_le (k : Proof.Sign.Plain) (o) (s : Noted E) (few : Hinted o) (h : Tidy E g k.pk s) :
    fixed g ((Proof.Sign.simulated C E outer k).forges k.pk o s.1) true ≤
      fixed g (accepting k.pk o) true + fixed g (loops k.pk s.2) true := by
  rw [(yields_forges _ _ o s.1 (yields_read (yields_outer g) s.1.2)).fixed]
  cases o with
  | none => exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by simp [forgesOf])) zero_le
  | some f =>
    by_cases n : tr g k.pk ∈ s.1.1.mus
    · refine le_trans (le_of_le_of_eq ?_ (congrArg (· true) ((fixed_map g _ (reads (s.2.map fun m =>
        Sum.inl (tr g k.pk ++ m)))).trans ((congrArg _ (fixed_reads g _)).trans (PMF.pure_map ..)))).symm) le_add_self
      obtain ⟨m, a, b⟩ := h.2 n
      refine pure_le fun _ => decide_eq_true ⟨⟨.inl (tr g k.pk ++ m), g _⟩, List.mem_map_of_mem (List.mem_map_of_mem a), ?_⟩
      exact b.trans (List.take_left' (length_take64 _)).symm
    refine le_trans ?_ le_self_add
    rw [fixed_accepting]
    refine pure_le fun ok => ?_
    obtain ⟨⟨a, b⟩, new⟩ := of_decide_eq_true ok
    have short : seen (inside g) s.1.2 f.2.ct = hashOf g f.2.ct := off g h.1 (by rw [b, length_take48]; decide)
    rw [apart g h.1 (Core.length_muOf ..) new, mu_free g k.pk h.1 n,
      show highOf (seen (inside g) s.1.2) k.pk f.2 = highOf (hashOf g) k.pk f.2 by unfold highOf; rw [short]] at b
    exact decide_eq_true ⟨⟨a, b⟩, few f rfl⟩

/-! ## The three programs -/
abbrev Caller := Given → Prog (Proof.Sign.Call Proof.Sign.Inner (Fin 8)) InReply Output
def whole (last : Proof.Sign.Plain → Output → Tries E.Block × Cover → Mixed Bool) (B : Caller) : Mixed Bool := sample (keys C) >>= fun k =>
  run (Proof.Sign.simulated C E outer k) C k.pk (last k) (B k.given) (.start, fun _ => none)
def winning := whole C E fun k => (Proof.Sign.simulated C E outer k).forges k.pk
def forging := whole C E fun k o _ => accepting k.pk o
def begin : Noted E := ((.start, fun _ => none), [])
def looping (B : Caller) : Mixed Bool := sample (keys C) >>= fun k =>
  (B k.given).serve (noting C E k) (begin E) >>= fun r => loops k.pk r.2.2
theorem fixed_le (B : Caller) (few : ∀ i, Leaves Hinted (B i)) :
    fixed g (winning C E B) true ≤ 1 * fixed g (forging C E B) true + fixed g (looping C E B) true + 0 := by
  rw [one_mul, add_zero]
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun k _ => ?_)
    ((avg_add ..).trans (congrArg₂ _ (bind_true ..) (bind_true ..)).symm))
  show fixed g (run (Proof.Sign.simulated C E outer k) C k.pk ((Proof.Sign.simulated C E outer k).forges k.pk) (B k.given) (begin E).1) true ≤
    fixed g (run (Proof.Sign.simulated C E outer k) C k.pk (fun o _ => accepting k.pk o) (B k.given) (begin E).1) true +
    fixed g ((B k.given).serve (noting C E k) (begin E) >>= fun r => loops k.pk r.2.2) true
  rw [run_noting C E k, run_noting C E k, fixed_bind, fixed_bind, fixed_bind, bind_true, bind_true, bind_true, ← avg_add]
  refine avg_le_avg fun r hr => ?_
  obtain ⟨a, b⟩ := serve_keeps g (noting_tidy C E g k) (few _) _ ⟨fun _ h => (h rfl).elim, fun h => (List.not_mem_nil h).elim⟩ r hr
  exact last_le C E g k r.1 r.2 a b
theorem looped_eq (B) : (looped C E).chance B = (lazy bothLaw (looping C E B) (fun _ => none) true).toReal := by
  rw [looped, chance_on]
  refine congrArg (fun p => (lazy bothLaw p (fun _ => none) true).toReal) (congrArg (Prog.draw _) (funext fun k => ?_))
  exact (congrArg (· >>= _) (serve_carry (noting C E) ..)).trans (bind_map_left ..)
theorem plain_eq (B) : (plain C E fun A => key.map (image A)).chance B =
    (lazy bothLaw (winning C E B) (fun _ => none) true).toReal := by
  rw [plain_body, winning, whole, Core.lazy_sample, keys, PMF.bind_bind]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg _ (funext fun A => ?_))
  rw [PMF.bind_bind]
  refine congrArg _ (funext fun T => ?_)
  rw [← Moment.tables.1 _ _ _ _ Both Inner.dist bothLaw toBoth fromBoth _
      (by rintro ((_ | _) | _) ((_ | _) | _) h <;> cases h <;> rfl) (by rintro ((_ | _) | _) <;> exact PMF.map_id _),
    show (fun z => fromBoth z <$> call (toBoth z)) = outer from funext (by rintro ((_ | _) | _) <;> rfl), via_body]
  simp only [Table.via_call]; rfl
theorem random_law {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T) :
    (lawWith (Env.random ν).answer p T).map Prod.fst = lazy ν p T := by
  induction p generalizing T with
  | ret a => exact PMF.pure_map ..
  | draw q k ih => exact (PMF.map_bind ..).trans (congrArg _ (funext fun b => ih b T))
  | ask z k ih =>
    refine (PMF.map_bind ..).trans ?_
    refine (congrArg (PMF.bind _) (funext fun r : V z × Tab V => ih r.1 r.2)).trans ?_
    cases h : T z
    · rw [lazy_ask_none _ h]; simp only [Env.random, h]; exact PMF.bind_map ..
    · rw [lazy_ask_some _ h]; simp only [Env.random, h]; exact PMF.pure_bind ..
theorem keys_eq : keys C = (unif (Common.Rho × Mat)).bind fun a => key.bind fun s =>
    (gridGaussian C.bits).map fun r => ⟨Common.PK.of a (image a.2 s), image a.2 s, r⟩ := by
  rw [Reprogram.unif_prod, PMF.bind_comm, keys]
  refine congrArg _ (funext fun A => ?_)
  rw [PMF.bind_comm, PMF.bind_map]; rfl
theorem hosted (k : Proof.Sign.Plain) (p : Prog (Proof.Sign.Call Proof.Sign.Inner (Fin 8)) InReply α) (s) (l : α × Proof.Sign.Plain × Tries E.Block × Cover → Mixed β)
    (K : β → Mixed Bool) : (p.serve (hosting C (Proof.Sign.simulated C E outer) (·.pk)) (k, s) >>= l) >>= K =
      p.serve ((Proof.Sign.simulated C E outer k).serve C k.pk) s >>= fun r => l (r.1, k, r.2) >>= K :=
  (LawfulMonad.bind_assoc (m := Mixed) ..).trans ((congrArg (· >>= _) (serve_hosting ..)).trans (bind_map_left ..))
theorem nma_eq (B) : World.rom.nma65 true ((toForger C E).run B) = (lazy bothLaw (forging C E B) (fun _ => none) true).toReal := by
  have a (p : Common.P Prop) : World.rom.env.Pr p = (lazy (fun _ => unif Out) ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_map, Core.map_decide]
    exact congrArg (fun q : PMF Prop => (q True).toReal) ((PMF.pure_bind ..).trans (random_law ..))
  refine (a _).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
  rw [forging, whole, Core.lazy_sample, keys_eq, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [PMF.bind_map]
  refine (congrArg (lazy _ · _) ((_root_.map_bind (m := Common.P) ..).trans (aside_bind ..))).trans ((moved ..).trans ?_)
  have same (ν ν' : (z : Bytes ⊕ Proof.Sign.Inner) → PMF (Both z)) (p p' : Mixed Bool) (U : Tab Both) (e : ∀ z, ν z = ν' z)
      (e' : p = p') (u : ∀ z, U z = none) : lazy ν p U = lazy ν' p' fun _ => none := by
    rw [funext u, funext e, e']
  refine (same _ bothLaw _ (sample (gridGaussian C.bits) >>= fun r => _) _ (fun z => ?_) (congrArg (Prog.draw _) (funext fun r => ?_))
    fun z => ?_).trans rfl
  · cases z <;> rfl
  · exact hosted C E ⟨Common.PK.of a (image a.2 s), image a.2 s, r⟩ _ _ _ _
  · cases z <;> rfl

/-- The simulated game under a stock key is key-only forgery, unless an input of the hash begins as its answer does. -/
theorem plain_le (B : Caller) (v : Gains) (b : v.Bounds Call.isOra B) (few : ∀ i, Leaves Hinted (B i)) :
    (plain C E fun A => key.map (image A)).chance B ≤
      World.rom.nma65 true ((toForger C E).run B) + max 0 (v.search 1 (own C) (1 / 2 ^ 512)) := by
  have : ∀ z, Countable (Both z) := by rintro (_ | z) <;> infer_instance
  have h := lazy_le bothLaw _ _ _ 1 0 fun g => fixed_le C E g B few
  rw [one_mul, add_zero] at h
  refine le_trans ?_ (add_le_add_right (looped_le C E B v b) _)
  rw [plain_eq, nma_eq, looped_eq, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) h
end Graupel.Key
