import Gyre.Keyed.Proof.RelabelDrive
import Gyre.Keyed.Proof.FollowTie
import Gyre.Engine.Proof.OnPoly
/-! # Parts of a dealing -/
noncomputable section
namespace Gyre.Keyed.Shape
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β γ : Type} {g : Whole p π} {wd : Batch p π → Script p π → ℕ} {keys : ℕ → Party p → Key} {enc : Text p π → Bytes}
  {z : Seeds p.N π} {ω : Coins p} {m : Mem p π} {f : Full p π} {T U : Big p π} {u : Full p π × Big p π}

theorem listed_nodup (M : Members p) (j : Party p) : (((List.finRange p.N).rotate (j.val + 1)).filter fun l => (M l).isSome).Nodup :=
  (List.nodup_rotate.2 (List.nodup_finRange _)).filter _
theorem listed_length (M : Members p) (j : Party p) :
    (((List.finRange p.N).rotate (j.val + 1)).filter fun l => (M l).isSome).length = #{i | (M i).isSome} := by
  rw [← List.toFinset_card_of_nodup (listed_nodup M j)]; congr 1; ext l; simp
theorem through_eq (ok : p.Ok) {M : Members p} (hM : p.f + 1 ≤ #{i | (M i).isSome}) (j : Party p) {s : Party p → Fq} {c : Poly p}
    (h : ∀ l ∈ seeded M j, c.at l = s l) : through M j s = c := by
  haveI : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
  have len : #(seeded M j).toFinset = p.f + 1 := by
    rw [seeded, List.toFinset_card_of_nodup ((listed_nodup M j).sublist (List.take_sublist ..)), List.length_take, listed_length, min_eq_left hM]
  have := Lagrange.eq_interpolate_of_eval_eq (s := (seeded M j).toFinset) (v := point) (r := s) (f := c.poly) (point_injective ok.1).injOn
    (Polynomial.degree_le_natDegree.trans_lt (by rw [len]; exact_mod_cast Nat.lt_succ_of_le c.natDegree_poly))
    fun l hl => (c.eval_poly l).trans (h l (List.mem_toFinset.1 hl))
  funext k
  refine (congrArg (Polynomial.coeff · k) this.symm).trans ?_
  simp [Poly.poly, Polynomial.coeff_monomial, Fin.val_inj]
theorem anchor_listed {M : Members p} (hM : 2 ≤ #{i | (M i).isSome}) (j : Party p) : (M (anchor M j)).isSome ∧ anchor M j ≠ j := by
  have len := listed_length M j
  have nd : ((List.finRange p.N).rotate (j.val + 1)).Nodup := List.nodup_rotate.2 (List.nodup_finRange p.N)
  obtain ⟨A, e⟩ : ∃ A, (List.finRange p.N).rotate (j.val + 1) = A ++ [j] :=
    ⟨(List.finRange p.N).drop (j.val + 1) ++ (List.finRange p.N).take j.val, by
      rw [List.rotate_eq_drop_append_take (by simp), List.take_succ_eq_append_getElem (by simp), ← List.append_assoc]; simp⟩
  unfold anchor seeded
  rw [e] at len nd ⊢
  rw [List.filter_append] at len ⊢
  cases e : A.filter fun l => (M l).isSome with
  | nil => rw [e, List.nil_append] at len; have := List.length_filter_le (fun l => (M l).isSome) [j]; simp at this; omega
  | cons a B =>
    have : a ∈ A.filter fun l => (M l).isSome := e ▸ List.mem_cons_self
    obtain ⟨h1, h2⟩ := List.mem_filter.1 this
    exact ⟨h2, fun k => (List.nodup_append.1 nd).2.2 a h1 j List.mem_cons_self k⟩
theorem spread_inlay {r : ℕ} (hr : r ≤ p.rows) (hp : p.rows ≤ 2 ^ 24) (v : Rows p Fq) (w : Long) : spread r (inlay r v w) = trim r v := by
  funext t
  have := t.isLt
  simp only [spread, trim, nth, inlay]
  split_ifs <;> first | rfl | omega | (congr 1; exact Fin.ext (by dsimp only; omega))
theorem closing_eq (ok : p.Ok) {M : Members p} (hM : p.f + 1 ≤ #{i | (M i).isSome}) (n) (x : Proc p π) (e links coins κ c u) :
    closing enc keys n x M e links coins κ (fun l => trim (Batch.rows (x.job, M)) (streamsOf c (x.job, M) x.party u l)) =
      publish enc x M e links (keys n) coins (fun t => (trim (Batch.rows (x.job, M)) c t).at x.party) κ (gaps (x.job, M) x.party u)
        (fun w => ask (.deal (x.job, M) x.party w)) fun γ => (header (Batch.rows (x.job, M)) c γ).sigma := by
  have : (fun t => through M x.party fun l => trim (Batch.rows (x.job, M)) (streamsOf c (x.job, M) x.party u l) t) =
      trim (Batch.rows (x.job, M)) c := funext fun t => through_eq ok hM _ fun l hl => by
    simp only [trim, streamsOf, gaps, if_pos hl, Pi.zero_apply]; split_ifs <;> simp [Poly.at]
  unfold closing
  dsimp only
  simp only [congrFun this]
  congr 1
  · funext l t; simp only [trim, streamsOf, gaps]; split_ifs <;> simp [Poly.at, trim, *]
  · funext γ k; simp only [header]; congr 1; funext t; simp only [trim]; split_ifs <;> rfl
theorem dealer_dealt {s : State p π} {n : ℕ} {x y : Proc p π} {M e} (hx : s.procs[n]? = some x) (h0 : x.members = none)
    (hM : M x.party = some n) (h1 : y.party = x.party) (h2 : y.job = x.job) (h3 : y.members = some (M, e)) (sid : Batch p π) (i : Party p) :
    State.dealer { s with procs := s.procs.set n y } sid i = if sid = (x.job, M) ∧ i = x.party then some (n, y) else s.dealer sid i := by
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  split
  · next c =>
    obtain ⟨rfl, rfl⟩ := c
    exact (dealer_iff (w := (n, y))).2 ⟨hM, List.getElem?_set_self lt, h1, h2, by rw [h3]; rfl⟩
  · next c =>
    unfold State.dealer
    cases e : sid.2 i with
    | none => rfl
    | some k =>
      by_cases hk : n = k
      · subst hk
        simp only [Option.bind_some, List.getElem?_set_self lt, hx, Option.filter_some, h0, h1, h2, h3]
        rw [if_neg, if_neg (by simp)]
        simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq]
        exact fun ⟨a, b, d⟩ => c ⟨Prod.ext b.symm d.symm, a.symm⟩
      · simp only [Option.bind_some, List.getElem?_set_ne hk]
def Mute : Service p.N π ⊕ In p π → Prop | .inl (.verify ..) | .inl (.link ..) => True | _ => False
theorem admit_mute {ans} (n x M e a b coins) : Path Mute ans (fun r => r.isSome → p.T ≤ #{i | (M i).isSome}) (checkList enc n x M e a b coins) := by
  have sb (i t σ) : Path Mute ans (fun _ => True) (signedBy enc i t σ) := by cases σ; trivial; exact ⟨trivial, fun _ _ => trivial⟩
  unfold checkList
  refine (Path.each' fun i => ?_).bind fun _ _ => (Path.each' fun i => sb ..).bind fun _ _ => (Path.each' fun i => ?_).bind fun _ _ => ?_
  · cases M i; trivial; exact sb ..
  · split
    · trivial
    · exact ⟨trivial, fun _ _ => trivial⟩
  · rw [Path.pure_iff]; split
    · next h => exact fun _ => h.2.2.1
    · intro h; cases h
theorem hostL_use (x : Service p.N π) (t) : hostL g keys z m (.inl x) t =
    (Env.closed.law (service p.C True True z x t.1)).map fun a => (a.1, a.2, t.2) := by
  rw [hostL, serving, service_closed, LL_closed, PMF.map_comp]; rfl
theorem RR_use (x : Service p.N π) : RR g (codeHost z wd ω (.inl x)) u = (Env.closed.law (service p.C True True z x u.1.shadow.book)).map
    fun a => (a.1, { u.1 with shadow := { u.1.shadow with book := a.2 } }, u.2) := by
  rw [codeHost, RR_congr (c' := fun s => (fun y => (y.1, { s with book := y.2 })) <$> closed (service p.C True True z x u.1.shadow.book))
    (by rw [service_closed]), RR_closed]
variable {s s' : Shadow p π} {l l' l₀ : List (In p π)}
theorem Tables'.adds (h : Tables' g wd keys s l T U) {κ} (w : Adds s s' {κ}) (hl : ∀ x ∈ l, x ∈ l')
    (h0 : ∀ a, U (.inl a) ≠ none → κ ∉ (a.elim id id).names) : Tables' g wd keys s' l' T U :=
  let ⟨ρ, h1, h2, h3, h4⟩ := h
  ⟨ρ, fun a b e => (h1 a b e).imp_left (.wider w.1), h2, h3, fun a u => (h4 a u).imp (hl _) fun k n =>
    ((k n).adds w).resolve_right fun ⟨_, c, d⟩ => h0 a u (c ▸ d)⟩
theorem Tables'.fresh (h : Tables' g wd keys s l T U) (L : Listed g s) (short : s.entries.length < q ^ 16) {sid a j} (e : trSid s sid = some a)
    (hj : j ∉ p.C) (d : s.dealer sid j = none) :
    U (.inr (.inl (a, .inl (j, none)))) = none ∧ ∀ w, T (.inl (.inl (.deal sid j w))) = U (.inl (.inl (.deal sid j w))) := by
  obtain ⟨ρ, h1, h2, h3, -⟩ := h
  refine ⟨by_contra fun c => ?_, fun w => h3 _ ?_⟩
  · obtain ⟨a', b, c, e'⟩ := h2 _ c
    have := (h1 _ _ c).1
    cases this <;> simp only [Cell, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true, false_and, exists_false] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rename_i k1 _ k3
    obtain rfl := sid_inj L short e k1
    obtain ⟨x, hx, -⟩ := k3; rw [d] at hx; cases hx
  · cases c : ρ (.inl (.deal sid j w)) with
    | none => rfl
    | some b =>
      cases (h1 _ _ c).1 with
      | corrupt _ k => exact absurd k hj
      | honest _ _ k => obtain ⟨x, hx, -⟩ := k; rw [d] at hx; cases hx
def wiring (x : Proc p π) (M : Members p) (links : Party p → Option (Bool × π.kem.CT × Key)) (k : Party p → Key) (κ : Party p → Digest)
    (item : Party p → Rows p Fq) : Code p π (Wires p π) :=
  each p.N fun l => (links l).elim (pure none) fun e =>
    (fun m => some ⟨e.1, e.2.1, m, κ l, item l⟩) <$> masked e.1 e.2 (x.job, M) x.party l (κ l) (k l)
def wired (g : Whole p π) (z : Seeds p.N π) (x : Proc p π) (M : Members p) (links : Party p → Option (Bool × π.kem.CT × Key)) (k : Party p → Key)
    (κ : Party p → Digest) (item : Party p → Rows p Fq) : Wires p π := fun l => (links l).map fun e =>
  ⟨e.1, e.2.1, k l + if e.1 = false ∧ l ∉ p.C ∧ uniformKey p.C True z l e.2.1 = some e.2.2 then
    gPriv g (.mask e.1 e.2.2 e.2.1 (x.job, M) x.party l (κ l)) else gPub g (.mask e.1 e.2.2 e.2.1 (x.job, M) x.party l (κ l)), κ l, item l⟩
def Masks : Service p.N π ⊕ In p π → Prop | .inr (.mask ..) => True | _ => False
def HeldC (g : Whole p π) (keys : ℕ → Party p → Key) (z : Seeds p.N π) : (x : Service p.N π ⊕ In p π) → Two Service.Reply In.Out x → Prop
  | .inr x, r => HeldL g keys z x r | _, _ => True
theorem path_wiring (x : Proc p π) (M links k κ item) :
    Path Masks (HeldC g keys z) (· = wired g z x M links k κ item) (wiring x M links k κ item) := by
  refine (Path.each (P := fun l r => r = wired g z x M links k κ item l) fun l => ?_).imp fun _ h => funext h
  unfold wired
  cases links l with
  | none => rfl
  | some e => exact ⟨trivial, fun r h => by cases h; rfl⟩
theorem wiring_left (x : Proc p π) (M links k κ item t) : ∀ r ∈ (lawWith (hostL g keys z m) (wiring x M links k κ item) t).support,
    r.1 = wired g z x M links k κ item ∧ r.2 = t := Path.holds (Inv := (· = t)) (fun y t' hy e r hr => by
  obtain _ | y := y
  · exact hy.elim
  cases y <;> try exact hy.elim
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  simp only [serving, LL_map, look, true_or, true_and] at hy
  rw [LL_ite (by trivial), PMF.pure_map, PMF.mem_support_pure_iff] at hy
  subst hy; exact ⟨rfl, e⟩) (path_wiring (keys := keys) x M links k κ item) rfl
theorem wiring_right (keys : ℕ → Party p → Key) (x : Proc p π) (M links k κ item) : ∀ r ∈ (lawWith (fun x => RR g (codeHost z wd ω x)) (wiring x M links k κ item) u).support,
    r.1 = wired g z x M links k κ item ∧ r.2.2 = u.2 ∧ r.2.1.shadow = u.1.shadow ∧ r.2.1.clash = u.1.clash ∧ ∀ y ∈ u.1.loose, y ∈ r.2.1.loose :=
  Path.holds (Inv := fun v : Full p π × Big p π => v.2 = u.2 ∧ v.1.shadow = u.1.shadow ∧ v.1.clash = u.1.clash ∧ ∀ y ∈ u.1.loose, y ∈ v.1.loose)
    (fun y v hy e r hr => by
      obtain _ | y := y
      · exact hy.elim
      cases y <;> try exact hy.elim
      simp only [codeHost, trueRead, Keyed.read, true_and] at hr
      split at hr <;> rename_i c
      · rw [RR_hidden, host_flat (by trivial), PMF.pure_map, PMF.mem_support_pure_iff] at hr
        subst hr; exact ⟨(if_pos c).symm, e⟩
      · rw [RR_table, host_flat (by trivial), PMF.pure_map, PMF.mem_support_pure_iff] at hr
        subst hr; exact ⟨(if_neg c).symm, e.1, e.2.1, e.2.2.1, fun y h => List.mem_cons_of_mem _ (e.2.2.2 y h)⟩)
    (path_wiring (keys := keys) x M links k κ item) ⟨rfl, rfl, rfl, fun _ => id⟩
end Gyre.Keyed.Shape
