import MoulinHelped.Adaptive.OnBytes.Quantum.Witness.Spec
import MoulinHelped.Adaptive.OnBytes.Witness.Falls
import Adaptive.Tables.Witness.CellsNamed
/-! # Adversaries that never query a KEM secret -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Witness
open Classical Common Finset Shared.Games Moulin.Proof
open _root_.Adaptive.Tables (Box pick)
open _root_.Adaptive.Tables.Box (symbols)
open Quantum (Tree Regs every)
open Common (Layer)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β γ σ Q Q' I I' I'' α' α'' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {S : Regs}
  {ok : Q → Prop} {ok' : Q' → Prop} {ok'' : Q'' → Prop}

/-! ## Programs and trees whose calls meet a test -/
theorem Only.bind {p : Prog Q R β} {f : β → Prog Q R γ} (h : Only ok p) (h' : ∀ b, Only ok (f b)) : Only ok (p.bind f) := by
  induction p with
  | ret a => exact h' a
  | draw q c ih => exact fun b => ih b (h b)
  | ask x c ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.map {p : Prog Q R β} (f : β → γ) (h : Only ok p) : Only ok (f <$> p) := h.bind fun _ => trivial
theorem Only.serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (u : ∀ x s, ok x → Only ok' (h x s)) {p : Prog Q R β} (v : Only ok p) (s : σ) :
    Only ok' (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw q c ih => exact fun b => ih b (v b) s
  | ask x c ih => exact (u x s v.1).bind fun r => ih r.1 (v.2 _) r.2
theorem Only.via {h : (x : Q) → Prog Q' R' (R x)} (u : ∀ x, ok x → Only ok' (h x)) {p : Prog Q R β} (v : Only ok p) : Only ok' (p.via h) := by
  induction p with
  | ret a => trivial
  | draw q c ih => exact fun b => ih b (v b)
  | ask x c ih => exact (u x v.1).bind fun r => ih r (v.2 r)
theorem only_any (p : Prog Q R β) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q c ih => exact ih
  | ask x c ih => exact ⟨trivial, ih⟩
theorem only_mapM {ι : Type} {f : ι → Prog Q R β} (h : ∀ i, Only ok (f i)) : ∀ l : List ι, Only ok (l.mapM f)
  | [] => trivial
  | i :: l => by rw [List.mapM_cons]; exact (h i).bind fun _ => (only_mapM h l).bind fun _ => trivial
theorem only_foldlM {ι : Type} {f : β → ι → Prog Q R β} (h : ∀ b i, Only ok (f b i)) : ∀ (l : List ι) b, Only ok (l.foldlM f b)
  | [], _ => trivial
  | i :: l, b => by rw [List.foldlM_cons]; exact (h b i).bind (only_foldlM h l)
theorem only_after {p : Prog Q R β} {t : β → Tree S Q R γ} (h : Only ok p) (h' : ∀ b, TreeOnly ok (t b)) : TreeOnly ok (Quantum.after p t) := by
  induction p with
  | ret a => exact h' a
  | draw q c ih => exact fun b => ih b (h b)
  | ask x c ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem TreeOnly.serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {fin : β → σ → Prog Q' R' γ} (u : ∀ x s, ok x → Only ok' (h x s))
    (w : ∀ a s, Only ok' (fin a s)) {t : Tree S Q R β} (v : TreeOnly ok t) (s : σ) : TreeOnly ok' (t.serve h fin s) := by
  induction t generalizing s with
  | ret a => exact only_after (w a s) fun _ => trivial
  | draw q c ih => exact fun b => ih b (v b) s
  | ask x c ih => exact only_after (u x s v.1) fun r => ih r.1 (v.2 _) r.2
  | act m op c ih => exact fun o => ih o (v o) s
  | layer l f c ih => exact ⟨fun x => (Only.serve u (v.1 x) s).map _, ih v.2 s⟩
theorem TreeOnly.cut (c : Q → Bool) (a : β) {t : Tree S Q R β} (v : TreeOnly ok t) (n : ℕ) : TreeOnly ok (t.cut c a n) := by
  induction t generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (v b) n
  | ask x f ih =>
    simp only [Tree.cut]
    split_ifs
    exacts [trivial, ⟨v.1, fun r => ih r (v.2 r) _⟩, ⟨v.1, fun r => ih r (v.2 r) _⟩]
  | act m op f ih => exact fun o => ih o (v o) n
  | layer l f c ih => exact ⟨v.1, ih v.2 n⟩
/-- On calls that meet ok, the layer makes calls below that meet ok'. -/
def Tame (L : Layer I R α I' R' α') (ok : Q → Prop) (ok' : Q' → Prop) : Prop := let below := Sum.elim ok' fun _ : L.Z => True
  (∀ i, Only below (L.first i)) ∧ (∀ x s, ok x → Only below (L.host x s)) ∧ ∀ a s, Only below (L.last a s)
theorem only_right {Z Z₀ : Type} {V : Z → Type} {V₀ : Z₀ → Type} {p : Prog (Q ⊕ Z) (Two R V) β} (h : Only (Sum.elim ok fun _ => True) p) :
    Only (Sum.elim ok fun _ : Z₀ ⊕ Z => True) (right (V₀ := V₀) p) := by
  induction p with
  | ret a => trivial
  | draw q c ih => exact fun b => ih b (h b)
  | ask x c ih => rcases x with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Tame.comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} (h : Tame L ok ok') (h' : Tame L' ok' ok'') : Tame (L.comp L') ok ok'' := by
  have inner (y) (s) (u : Sum.elim ok' (fun _ : L.Z => True) y) : Only (Sum.elim ok'' fun _ => True) (L'.inner L.V y s) := by
    rcases y with x | z
    exacts [only_right (h'.2.1 x s u), ⟨trivial, fun _ => trivial⟩]
  exact ⟨fun i => (only_right (h'.1 i)).bind fun y => (Only.serve inner (h.1 _) _).map _, fun x s u => (Only.serve inner (h.2.1 x s.1 u) _).map _,
    fun a s => (Only.serve inner (h.2.2 a s.1) _).bind fun r => only_right (h'.2.2 ..)⟩

/-! ## A fall reads no KEM secret -/
def FallMove (x : ByteMove G) : Prop := ∃ h, x = .fall h
def FallVault (x : Vault G) : Prop := ∃ h p f l R, x = .fall h p f l R
def FallSec (x : SecretCall G) : Prop := ∃ h a b, x = .fall h a b
def FallLow : StepCall G ⊕ SecretCall G → Prop := Sum.elim (fun _ => True) FallSec
def FallRing (x : RingCall G) : Prop := ∃ h, x = .fall h
theorem lift_inl {Z : Type} {V : Z → Type} {p : Prog Q R β} (h : Only ok p) :
    Only (Sum.elim ok fun _ : Z => True) (p.via fun y => (.ask (.inl y) .ret : Prog (Q ⊕ Z) (Two R V) (R y))) := by
  refine Only.via (fun _ u => ?_) h; exact ⟨u, fun _ => trivial⟩
theorem lift_inr {Z : Type} {V : Z → Type} (p : Prog Z V β) :
    Only (Sum.elim ok fun _ : Z => True) (p.via fun y => (.ask (.inr y) .ret : Prog (Q ⊕ Z) (Two R V) (V y))) := by
  refine Only.via (fun _ _ => ?_) (only_any p); exact ⟨trivial, fun _ => trivial⟩
theorem wire_tame (k : Kit G) : Tame (wire k α) FallMove FallVault := by
  refine ⟨fun _ => trivial, ?_, fun _ _ => trivial⟩
  rintro _ s ⟨h, rfl⟩
  refine lift_inl ?_
  show Only _ (fallHost k h s)
  by_cases u : k.host h = h ∧ h ∉ s.fallen ∧ G.Bears (s.fallen ∪ k.places h)
  · rw [OnBytes.Witness.fall_yes k s h u]; exact ⟨⟨_, _, _, _, _, rfl⟩, fun _ => trivial⟩
  · rw [OnBytes.Witness.fall_no k s h u]; trivial
theorem vault_tame : Tame (vault (G := G) false I α) FallVault FallLow := by
  refine ⟨fun _ => trivial, ?_, fun _ _ => trivial⟩
  rintro _ s ⟨h, p, f, l, R, rfl⟩
  refine Only.map _ (lift_inl ?_)
  refine Only.bind (only_mapM (fun j => ?_) p) fun _ => ?_
  exacts [⟨trivial, fun _ => trivial⟩, ⟨⟨_, _, _, rfl⟩, fun _ => trivial⟩]
theorem core_tame (last : α → Stand G → X Bool) : Tame (core last) FallLow FallSec := by
  refine ⟨fun _ => trivial, fun x s u => ?_, fun _ _ => lift_inr _⟩
  rcases x with x | x
  exacts [lift_inr _, ⟨u, fun _ => trivial⟩]
theorem safe_tame (k : Kit G) : Tame (safe k false) FallSec FallRing := by
  refine ⟨fun _ => trivial, ?_, fun _ _ => trivial⟩
  rintro _ s ⟨h, a, b, rfl⟩
  refine ⟨⟨_, rfl⟩, fun r => ?_⟩
  show Only _ (Prog.bind (List.foldlM (Safe.reveal r.2) s _) _)
  refine Only.bind (only_foldlM (fun t n => ?_) _ _) fun _ => trivial
  unfold Safe.reveal
  cases (t.sources[n]?.filter (·.coin = none))
  exacts [trivial, fun _ => trivial]
theorem upper_tame (k : Kit G) (last : α → Stand G → X Bool) : Tame (upper k last) FallMove FallRing :=
  ((wire_tame k).comp (vault_tame.comp (core_tame last))).comp (safe_tame k)

/-! ## The player of a calm adversary queries no secret -/
/-- No query of the PRF under a KEM secret. -/
def Idle {K T : Type} {M : Box K} (c : M.Call T) : Prop := ∀ p x, c ≠ .hash p x
theorem player_idle (k : Kit G) (last : α → Stand G → X Bool) (A : Foe G α) (n : ℕ) (h : ∀ i, TreeOnly Calm (A.tree i)) (i) :
    TreeOnly Idle ((player k (upper k last) A n).tree i) := by
  let U := upper k last
  have t := upper_tame k last
  have sp {β : Type} {p : Prog (RingCall G ⊕ U.Z) (Two RingCall.Reply U.V) β} (v : Only (Sum.elim FallRing fun _ => True) p) :
      Only (Sum.elim FallRing fun _ : Side U => True) (p.via (spread U)) := by
    refine Only.via (fun x u => ?_) v
    rcases x with x | z; exacts [⟨u, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩]
  have r (j) : TreeOnly (Sum.elim FallRing fun _ => True) ((ringed U A n).tree j) := by
    refine TreeOnly.cut _ _ (only_after (sp (t.1 j)) fun y => TreeOnly.serve (fun x s u => ?_) (fun a s => sp (t.2.2 a s)) (h _) _) _
    cases x with
    | ora z => exact ⟨trivial, fun _ => trivial⟩
    | fall j => exact sp (t.2.1 _ s ⟨j, rfl⟩)
    | fn f =>
      cases f with
      | prf key w y =>
        show Only _ (if w = label "pair" then _ else _)
        rw [if_neg fun e => u key y (by rw [e])]; exact ⟨trivial, fun _ => trivial⟩
      | _ => exact ⟨trivial, fun _ => trivial⟩
    | _ => exact u.elim
  refine TreeOnly.serve (h := Book.answer) (fin := fun a _ => pure a) (fun x b u => ?_) (fun _ _ => trivial) (r _) _
  rcases x with x | y
  · obtain ⟨j, rfl⟩ := u
    refine ⟨nofun, fun _ => Only.map _ (only_mapM (fun e => ?_) _)⟩
    split_ifs
    exacts [⟨nofun, fun _ => trivial⟩, trivial]
  · exact ⟨nofun, fun _ => trivial⟩

/-! ## What the solvers report -/
/-- Each output of the tree meets P. -/
def Outs (P : β → Prop) : Tree S Q R β → Prop
  | .ret a => P a | .draw _ k => ∀ b, Outs P (k b) | .ask _ k => ∀ r, Outs P (k r) | .act _ _ k => ∀ o, Outs P (k o) | .layer _ _ k => Outs P k
theorem outs_after {P : γ → Prop} (p : Prog Q R β) {t : β → Tree S Q R γ} (h : ∀ b, Outs P (t b)) : Outs P (Quantum.after p t) := by
  induction p with
  | ret a => exact h a
  | draw q c ih => exact ih
  | ask x c ih => exact ih
theorem ends_bind {P : γ → Prop} (p : Prog Q R β) {f : β → Prog Q R γ} (h : ∀ b, Leaves P (f b)) : Leaves P (p.bind f) := by
  induction p with
  | ret a => exact h a
  | draw q c ih => exact ih
  | ask x c ih => exact ih
theorem ends_map {P : β → Prop} {P' : γ → Prop} {f : β → γ} (u : ∀ a, P a → P' (f a)) {p : Prog Q R β} (h : Leaves P p) : Leaves P' (f <$> p) := by
  induction p with
  | ret a => exact u a h
  | draw q c ih => exact fun b => ih b (h b)
  | ask x c ih => exact fun r => ih r (h r)
theorem ends_serve {P : β → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {p : Prog Q R β} (v : Leaves P p) (s : σ) : Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact v
  | draw q c ih => exact fun b => ih b (v b) s
  | ask x c ih => exact ends_bind _ fun r => ih r.1 (v _) r.2
theorem ends_via {P : β → Prop} (h : (x : Q) → Prog Q' R' (R x)) {p : Prog Q R β} (v : Leaves P p) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact v
  | draw q c ih => exact fun b => ih b (v b)
  | ask x c ih => exact ends_bind _ fun r => ih r (v r)
theorem ends_aside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {P : β → Prop} {p : Prog (Q ⊕ Z) (Two R V) β} (v : Leaves P p) : Leaves P (aside ν p) :=
  ends_map (f := Prod.fst) (fun _ u => u) (ends_serve (keeps ν) v fun _ => none)
theorem Outs.shadow {P : β → Prop} {t : Tree S Q R β} (h : Outs P t) (ψ) : Leaves P (t.shadow ψ) := by
  induction t generalizing ψ with
  | ret a => exact h
  | draw q c ih => exact fun b => ih b (h b) ψ
  | ask x c ih => exact fun r => ih r (h r) ψ
  | act m op c ih => exact fun o => ih o (h o) _
  | layer l f c ih => exact ends_bind _ fun _ => ih h _
theorem pr_zero (E : Env Q R) {p : Prog Q R Prop} (h : Leaves (¬ ·) p) : E.Pr p = 0 := by
  have u (s) : ∀ a ∈ (lawWith E.answer p s).support, ¬ a.1 := by
    induction p generalizing s with
    | ret a => intro b m; rw [lawWith, PMF.mem_support_pure_iff] at m; rw [m]; exact h
    | draw q c ih => intro b m; obtain ⟨y, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih y (h y) s b m
    | ask x c ih => intro b m; obtain ⟨y, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih y.1 (h _) y.2 b m
  rw [Env.Pr, (PMF.apply_eq_zero_iff ..).2 fun m => ?_, ENNReal.toReal_zero]
  obtain ⟨s, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨a, m, e⟩ := (PMF.mem_support_map_iff ..).1 m
  exact u s a m (e ▸ trivial)
/-- All reported points meet ok. -/
def Reported (ok : Q → Prop) (r : Option (Set Q × σ)) : Prop := ∀ y ∈ r, ∀ x ∈ y.1, ok x
theorem met_ok {l : Finset (Fin S.K)} {f : S.X → Prog Q R S.V} (v : ∀ x, Only ok (f x)) {x z} (h : Quantum.Puncture.Meets (· = x) l f z) : ok x := by
  obtain ⟨u, -, y, c, e, rfl⟩ := h
  have := v (z.1 u); rw [e] at this; exact this.1
theorem report_ok (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (cl hit stop w) {t : Tree S Q R β} (v : TreeOnly ok t) (s : σ) :
    Outs (Reported ok) (Quantum.Weak.wreport h cl hit stop w t s) := by
  induction t generalizing s with
  | ret a => exact nofun
  | draw q c ih => exact fun b => ih b (v b) s
  | ask x c ih =>
    simp only [Quantum.Weak.wreport]
    split_ifs
    · rintro _ ⟨⟩ _ rfl; exact v.1
    · exact nofun
    · exact nofun
    · exact outs_after _ fun r => ih r.1 (v.2 _) r.2
  | act m op c ih => exact fun o => ih o (v o) s
  | layer l f c ih =>
    intro o
    fin_cases o
    · exact ih v.2 s
    · rintro o _ ⟨⟩ x ⟨z, -, m⟩; exact met_ok v.1 m
theorem ite_ind {P : Tree S Q R β → Prop} {c : Prop} [Decidable c] {a b} (h : c → P a) (h' : ¬ c → P b) : P (if c then a else b) := by
  split_ifs with u; exacts [h u, h' u]
theorem pick_ok (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (qu c test halt w) {t : Tree S Q R β} (v : TreeOnly ok t) (s : σ) (i) :
    Outs (Reported ok) (pick h qu c test halt w t s i) := by
  induction t generalizing s i with
  | ret a => exact nofun
  | draw q f ih => exact fun b => ih b (v b) s i
  | ask x f ih =>
    rw [pick]
    refine ite_ind (fun _ => ?_) fun _ => ite_ind (fun _ => nofun) fun _ => outs_after _ fun r => ih r.1 (v.2 _) r.2 _
    rintro _ ⟨⟩ _ rfl; exact v.1
  | act m op f ih => exact fun o => ih o (v o) s i
  | layer l f g ih =>
    rw [pick]
    split
    · rintro o _ ⟨⟩ x ⟨z, -, m⟩; exact met_ok v.1 m
    · intro o
      fin_cases o
      · exact ih v.2 s _
      · exact nofun
variable {K T : Type} {RT : T → Type} [Fintype K] [Nonempty K] {M : Box K} (C : M.Cells) (pt) (E : Env T RT) {P : M.Player RT β}
theorem many_zero {ι : Type} [Fintype ι] {D} (h : ∀ i, Leaves (¬ ·) (D i)) (real) : M.many ι E D real = 0 :=
  pr_zero _ fun _ _ _ => ends_via _ (h _)
theorem accepts_zero [Subsingleton M.E] (h : ∀ i, TreeOnly Idle (P.tree i)) (g cl w real) : C.accepts pt E P g cl w real = 0 := by
  refine many_zero E (fun i => ends_map (P := Reported Idle) ?_ (ends_aside _ (Outs.shadow (fun z => ?_) _))) real
  · rintro (_ | ⟨Y, s⟩) u w
    · exact w
    · rcases w with ⟨e, -, e', n, -⟩ | ⟨c, m, e, -, w⟩
      · exact n (Subsingleton.elim ..)
      · cases c with
        | hash p x => exact u _ rfl _ m p x rfl
        | _ => exact w
  · dsimp only
    split_ifs
    · rintro _ ⟨⟩ _ m; exact m.elim
    · exact report_ok _ _ _ _ _ (h _) _
    · exact nofun
theorem reads_zero (h : ∀ i, TreeOnly Idle (P.tree i)) (g qu N w real) : C.reads pt E P g qu N w real = 0 := by
  refine many_zero E (fun i => ?_) real
  intro j
  refine ends_map (P := Reported Idle) ?_ (ends_aside _ (Outs.shadow ?_ _))
  · rintro r u ⟨y, m, c, m', e, -, w⟩
    cases c with
    | hash p x => exact u _ m _ m' p x rfl
    | _ => exact w
  · intro z
    dsimp only
    split_ifs
    · exact nofun
    · exact fun _ => pick_ok _ _ _ _ _ _ (h _) _ _
theorem advantage_le (g cl w) : C.advantage pt E P g cl w ≤ 1 :=
  (sub_le_self _ ENNReal.toReal_nonneg).trans (Env.pr_le_one _ _)
theorem walks : Walks := fun G k α last A q n J s s0 => by
  have card : (Fintype.card (pairCells k).Γ : ℝ) = #k.pairs := by simp
  constructor
  · have a (pt cl w) : ∑ g, (pairCells k).advantage pt (side (upper k last)) (player k (upper k last) A n) g cl w ≤ #k.pairs :=
      (sum_le_sum fun g _ => advantage_le _ _ _ g cl w).trans (by simp)
    have r (pt w) := card ▸ _root_.Adaptive.Tables.Witness.Named.reads_free (pairCells k) pt (side (upper k last)) (player k (upper k last) A n) q n w
    exact ⟨⟨s0, Nat.cast_nonneg _, Nat.cast_nonneg _⟩, ⟨fun _ _ => a .., a ..⟩, ⟨fun _ _ => a .., a ..⟩, a .., ⟨fun _ _ => ⟨r .., r ..⟩, r .., r ..⟩, r ..⟩
  · intro one calm
    have : Subsingleton (box k).E := Fintype.card_le_one_iff_subsingleton.1 (by
      have : (Fintype.card (Spot k) : ℝ) = places k := by simp [places]
      exact_mod_cast this.trans_le one)
    have i := player_idle k last A n calm
    have a (pt cl w) : ∑ g, (pairCells k).advantage pt (side (upper k last)) (player k (upper k last) A n) g cl w ≤ 0 := by
      simp only [Box.Cells.advantage, accepts_zero _ _ _ i, sub_self, sum_const_zero, le_refl]
    have r (pt w) : (pairCells k).Reads pt (side (upper k last)) (player k (upper k last) A n) q n w 0 := by
      simp only [Box.Cells.Reads, reads_zero _ _ _ i, sub_self, abs_zero, sum_const_zero, le_refl, and_self]
    exact ⟨⟨s0, le_rfl, le_rfl⟩, ⟨fun _ _ => a .., a ..⟩, ⟨fun _ _ => a .., a ..⟩, a .., ⟨fun _ _ => ⟨r .., r ..⟩, r .., r ..⟩, r ..⟩
end MoulinHelped.Adaptive.OnBytes.Superposed.Witness
