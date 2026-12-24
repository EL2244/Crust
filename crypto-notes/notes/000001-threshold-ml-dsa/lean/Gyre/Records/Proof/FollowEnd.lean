import Gyre.Records.Proof.FollowMono
import Gyre.Records.Proof.FollowTie
import Gyre.Engine.Proof.Formed
/-! # From single moves to whole runs: the start, the run and the end -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf dealt program slice pointsOf node tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}
variable {g : Whole p π} {z : Seeds p.N π} {wd : Batch p π → Script p π → ℕ} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq} {enc : Text p π → Bytes} {H : Bytes → Out} {E : Rho → Mat}

theorem tied_start (ap : z.Apart) : Tied g z ω enc (reader g z wd ω gf) Full.start.shadow Full.start.shadow ⟨[], [], [], [], []⟩ where
  twin := rfl
  bare := ⟨rfl, by simp [Full.start]⟩
  listed n e h := by simp [Full.start] at h
  shows sid i y h := by simp [Full.start, Shadow.dealer] at h
  good := good_start ap rfl
  length := rfl
  procs n x h := by simp [Full.start] at h
  said y h := by simp at h
  disk := .nil
  first := .nil
  shown n h := by simp [Full.start] at h
theorem forall₂_left {R : α → β → Prop} {l l'} (h : List.Forall₂ R l l') {a} (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => cases ha
  | cons r _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨b, hb, r⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, r⟩
theorem forall₂_map {γ : Type} {f : α → γ} {f' : β → γ} {l l'} (h : List.Forall₂ (fun a b => f a = f' b) l l') : l.map f = l'.map f' := by
  induction h with
  | nil => rfl
  | cons r _ ih => simp [r, ih]
theorem forall₂_right {R : α → β → Prop} {l l'} (h : List.Forall₂ R l l') {b} (hb : b ∈ l') : ∃ a ∈ l, R a b :=
  forall₂_left (R := flip R) h.flip hb
theorem fit_com {a : Name p} (h : a.Fit) : a.com.Fit := by cases a; exacts [h, h.2]
section
variable [Countable π.kem.EK] {s s' : Shadow p π} {t : Reshare.State p} (T : Tied g z ω enc (reader g z wd ω gf) s s' t)
  (short : s.entries.length < q ^ 16)
include T short
/-- Protection passes to the translated root. -/
theorem Tied.protects {a b} (h : trName s a = some b) (w : s.state.Protects a) : t.Protects b := by
  refine ⟨(trName_fit h).2 w.1, fun x hx old new e r f => ?_⟩
  obtain ⟨y, hy, h1, -⟩ := forall₂_right T.first hx
  have h2 := (trSid_iff.1 h1).1
  cases hj : y.1.1 with
  | keygen => rw [hj, trTask_keygen, Option.some.injEq] at h2; rw [← h2] at e; cases e
  | sign => rw [hj] at h2; obtain ⟨_, -, h3⟩ := trTask_sign.1 h2; rw [h3] at e; cases e
  | reshare o R k =>
    rw [hj] at h2; obtain ⟨c, hc, h3⟩ := trTask_reshare.1 h2; rw [h3] at e; cases e
    exact w.2 y hy o R k hj (name_inj T.listed short (r ▸ trName_root hc) h) ((trName_fit hc).1 f)
/-- An excuse in the ideal game has an honest voucher, and so it is the image of an excuse in game 4. -/
theorem Tied.excused {a b m} (h : trName s a = some b) (w : t.Excused b m) : s.state.Excused a m := by
  obtain ⟨name, k, B, r, M, V, e1, ok, fit, big⟩ := w
  have src (j) (hj : (j, ((⟨.sign name k B, r⟩ : Task p), M), Statement.vouch (V ++ [.message m])) ∈ t.said) :
      ∃ (job : Job p π) (V' : Script p π), trTask s job = some ⟨.sign name k B, r⟩ ∧
        trView s (job, M) (V'.push (.message m)) = some (V ++ [.message m]) ∧ ∃ x ∈ s.state.procs,
        x.party = j ∧ x.job = job ∧ x.members.map (·.1) = some M ∧ .vouch (V'.push (.message m)) ∈ x.said := by
    obtain ⟨n, x, M', h1, h2, h3, h4, c, h5, h6⟩ := T.said _ hj
    obtain ⟨h7, rfl⟩ := trSid_iff.1 h4
    cases c <;> simp only [trClaim, Option.map_eq_some_iff, Statement.vouch.injEq, reduceCtorEq, and_false, exists_false,
      Option.some.injEq] at h6
    rename_i U
    obtain ⟨_, h6, rfl⟩ := h6
    have : U.rest = V.tail ++ [.message m] := by
      unfold trView at h6; split at h6 <;> [skip; cases h6]
      cases V <;> simp_all
    have eU : U = Script.push ⟨U.D, U.heads, V.tail⟩ (.message m) := by cases U; simp_all [Script.push]
    exact ⟨x.job, _, h7, by rw [← eU]; exact h6, x, List.mem_of_getElem? h1, h3, rfl, by simp [h2], eU ▸ h5⟩
  obtain ⟨j, hj⟩ : ∃ j, (j, ((⟨.sign name k B, r⟩ : Task p), M), Statement.vouch (V ++ [.message m])) ∈ t.said := by
    by_contra ne
    rw [filter_eq_empty_iff.2 fun j _ hj => ne ⟨j, hj⟩, card_empty] at big
    have := ok.2.1; have : #(p.C ∩ name.com.members) ≤ name.com.f := fit_com fit
    omega
  obtain ⟨job, V₀, j₀, v₀, -⟩ := src j hj
  obtain ⟨n, r', rfl, hn⟩ : ∃ n r', job = .sign n k B r' ∧ trName s n = some name := by
    cases job with
    | keygen => cases j₀
    | sign n _ _ r' => obtain ⟨c, hc, e⟩ := trTask_sign.1 j₀; cases e; exact ⟨n, r', rfl, hc⟩
    | reshare => obtain ⟨c, hc, e⟩ := trTask_reshare.1 j₀; cases e
  rw [trName_com hn] at ok big
  refine ⟨n, k, B, r', M, V₀, name_inj T.listed short (e1 ▸ trName_root hn) h, ok, (trName_fit hn).1 fit,
    big.trans (Nat.add_le_add_left (card_le_card fun i hi => ?_) _)⟩
  obtain ⟨job, V', j', v', x, hx⟩ := src i (mem_filter.1 hi).2
  obtain rfl := task_inj T.listed short j' j₀
  exact mem_filter.2 ⟨mem_univ _, x, view_inj T.listed short v' v₀ ▸ hx⟩
omit short in
theorem Tied.born : t.born.length ≤ s.state.born.length := by
  rw [← List.length_map (fun a : Batch p π => (a.1.task, a.2))]
  refine (List.subperm_of_subset (Engine.nodup_eraseDups _) fun b hb => ?_).length_le
  simp only [Reshare.State.born, State.born, List.mem_eraseDups, List.mem_filterMap, List.mem_reverse, List.mem_map] at hb ⊢
  obtain ⟨x, hx, e⟩ := hb
  obtain ⟨y, hy, h1, -⟩ := forall₂_right T.first hx
  obtain ⟨h2, h3⟩ := trSid_iff.1 h1
  cases hj : y.1.1 with
  | keygen =>
    rw [hj, trTask_keygen, Option.some.injEq] at h2; rw [← h2] at e; cases e
    exact ⟨y.1, ⟨y, hy, by rw [hj]⟩, Prod.ext (by rw [hj]; exact h2) h3.symm⟩
  | sign => rw [hj] at h2; obtain ⟨_, -, h4⟩ := trTask_sign.1 h2; rw [h4] at e; cases e
  | reshare => rw [hj] at h2; obtain ⟨_, -, h4⟩ := trTask_reshare.1 h2; rw [h4] at e; cases e
end
/-- A win of game 4 that is not bad is a win in the ideal game, under the translated name. -/
theorem tied_wins [Countable π.kem.EK] {s s' t} (T : Tied g z ω enc (reader g z wd ω gf) s s' t) (nb : ¬ s.Bad) {NG N y}
    (w : Wins H E NG N y s.state) : ∃ b, trName s y.1 = some b ∧ IdealWins H E NG N (b, y.2) t := by
  obtain ⟨w1, ⟨i, w2⟩, w3, w4, w5, w6, w7⟩ := w
  have short : s.entries.length < q ^ 16 := not_le.1 fun h => nb (.inl h)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 w2
  obtain ⟨d, -, -, d2, -⟩ := forall₂_left T.disk (stored_mem hv)
  refine ⟨d.2.1, d2, by rw [trName_key d2]; exact w1, ⟨i, by rw [stored_eq T short d2]; exact w2⟩, (trName_fit d2).2 w3,
    T.protects short (trName_root d2) w4, fun h => w5 (T.excused short (trName_root d2) h), T.born.trans w6, ?_⟩
  rw [← forall₂_map (f := fun a : Batch p π × Script p π × ℕ => a.2.2) (T.first.imp fun _ _ r => r.2.2)]; exact w7
/-- The single calls, for all tables, with an invariant `J` of the noted shares. -/
def Steps (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) (enc : Text p π → Bytes) H E z keys ω g, Countable π.kem.EK → p.N ≤ 2 ^ 20 →
  p.rows ≤ 2 ^ 24 → Injective enc → ∃ J : Shadow p π → (ℕ → Party p → Vec 5 Fq) → Prop, J Full.start.shadow 0 ∧ ∀ x s s' t gf,
    Tied g z ω enc (reader g z (widthOf Γ H E) ω gf) s s' t → J s gf → ¬ s.Bad → let gf' := noteAt Γ H E x s.state gf
    Coupled (fun r r' => r.2.Bad ∨ r.1 = r'.1 ∧ Tied g z ω enc (reader g z (widthOf Γ H E) ω gf') r.2 r'.2.1 r'.2.2 ∧ J r.2 gf') 1 0
      (lft g (hostSim z keys ω gf' enc Γ H E x) s) (rgt g ω Γ H E (respond z enc Γ H E keys x) (s', t))
theorem tracks_of {Γ : Suite} (h : Steps Γ) : Tracks Γ := fun p π enc H E 𝒜 NG N _ _ ⟨hN, hr, _, hc, inj, _⟩ z keys ω g ap => by
  obtain ⟨J, j₀, h⟩ := h p π enc H E z keys ω g hc hN hr inj
  have proj := lawWith_abs (h := fun x m => fixed g (hostDeep z keys ω enc Γ H E x m))
    (h' := hostNoted z keys ω enc Γ H E g) (fun m => (m.shadow, m.gifts)) (fixed_hostNoted z keys ω enc Γ H E g) (𝒜 z.public) .start
  have run := until_bad (h := hostNoted z keys ω enc Γ H E g)
    (h' := fun x u => rgt g ω Γ H E (respond z enc Γ H E keys x) u) (Bad := fun s => s.1.Bad)
    (Inv := fun s u => Tied g z ω enc (reader g z (widthOf Γ H E) ω s.2) s.1 u.1 u.2 ∧ J s.1 s.2)
    (fun x s b r hr => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact (leaves_fixed ((Gains.hostSim z keys ω _ enc Γ H E x).out s.1) y hy).bad b)
    (fun x s u T nb => PMF.map_id (rgt g ω Γ H E _ u) ▸ Coupled.map (h x s.1 u.1 u.2 s.2 T.1 T.2 nb)) (𝒜 z.public)
    (s := (Full.start.shadow, 0)) (t := (Full.start.shadow, ⟨[], [], [], [], []⟩)) (.inr ⟨tied_start ap, j₀⟩)
  rw [fixed_serve, rightRun, fixed_bind, mean_bind, fixed_serve]
  refine (mean_ind_mono _ (E' := fun y => Wins H E NG N y.1 y.2.shadow.state ∧ ¬ y.2.shadow.Bad)
    fun y _ w => ⟨w.1, fun b => w.2 (.inr b)⟩).trans ?_
  rw [← mean_map _ (fun y : _ × Full p π => (y.1, y.2.shadow, y.2.gifts)) fun y => Common.ind (Wins H E NG N y.1 y.2.1.state ∧ ¬ y.2.1.Bad), proj]
  refine le_trans (run _ _ (fun _ => ind_le_one _) fun r r' e => ?_) (le_of_eq ((add_zero _).trans (one_mul _)))
  by_cases w : Wins H E NG N r.1 r.2.1.state ∧ ¬ r.2.1.Bad
  swap; · rw [ind_neg w]; exact zero_le
  obtain ⟨e, T, -⟩ := e.resolve_left w.2
  obtain ⟨b, hb, iw⟩ := tied_wins T w.2 w.1
  obtain ⟨y, s', t⟩ := r'
  obtain ⟨_, s, gf⟩ := r
  cases e
  have c := couple_blind (g := g) (ω := ω) (Γ := Γ) (H := H) (E := E) (t := t)
    (Blind.name y.1 s s'.state T.same).1 (Tri.name T.listed y.1)
  rw [← T.twin] at c
  rw [fixed_bind, mean_bind]
  refine (ind_le_one _).trans ((mean_const (lft g (name y.1).run s) 1).ge.trans (le_trans (c _ _ (fun _ => le_rfl) fun a a' e => ?_)
    (le_of_eq ((add_zero _).trans (one_mul _)))))
  obtain ⟨rfl, ⟨-, -, e1, e2⟩, -⟩ := e
  have : a.1 = some b := by rw [e1, e2 (Option.isSome_iff_exists.2 ⟨b, hb⟩)]; exact hb
  refine le_trans ?_ (Eq.ge (mean_pure _ _))
  simp only [this, Option.getD_some]; exact (ind_pos iw).ge
end Gyre.Records
