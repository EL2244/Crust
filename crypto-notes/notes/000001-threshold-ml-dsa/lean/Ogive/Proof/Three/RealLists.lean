import Ogive.Proof.Three.RealBlocks
/-! # List and Reclaim on both sides -/
noncomputable section
namespace Ogive.Three.Proof.RealStep
open Classical Finset Common Common.Hop Three.Front
open Function hiding eval
variable {Γ : Setting} {α : Type} {g : Table Γ} {a : Rho × Mat} {x₀ : Option Pair} {β β' : Books Γ} {e e' : Extra Γ} {σ : State Γ} {i : Γ.Party} {d : Hash}

/-- The books agree at the list d of the party i. -/
def Agree (β β' : Books Γ) (e e' : Extra Γ) (y : Γ.Party × Hash) : Prop :=
  β'.lists y = β.lists y ∧ β'.stages y = β.stages y ∧ β'.sealed y = β.sealed y ∧ e'.digs y = e.digs y ∧ e'.lbs y = e.lbs y
theorem Step.congr {pb ph} (h : Step g β e i d pb ph) (pools : β'.pools = β.pools) (x : Agree β β' e e' (i, d)) : Step g β' e' i d pb ph := by
  have seat (pid) : β'.seat i pid = β.seat i pid := by simp only [Books.seat, pools]
  cases ph <;> simp only [Step, x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, Books.at, seat] at h ⊢ <;> exact h
theorem Kept.agree {k} (h : Kept g β e i k) (pools : β'.pools = β.pools) (sent : β'.sent = β.sent) (opens : β'.opens = β.opens)
    (x : ∀ d, Agree β β' e e' (i, d)) : Kept g β' e' i k :=
  h.congr pools (fun _ => by rw [sent]) (fun _ => by rw [opens]) (fun d => (x d).1) (fun d => (x d).2.1) (fun d => (x d).2.2.1) (fun d => (x d).2.2.2.1) fun d => (x d).2.2.2.2
theorem Kept.setList {k l} (h : Kept g β e i k) (pools : β'.pools = β.pools) (sent : β'.sent = β.sent) (opens : β'.opens = β.opens)
    (x : ∀ d', d' ≠ d → Agree β β' e e' (i, d')) (new : (∃ r, β'.lists (i, d) = some ⟨l.pid, l.mu, l.places, r⟩) ∧ Step g β' e' i d l.more.pb l.more.phase) :
    Kept g β' e' i (k.setList d (some l)) := by
  refine ⟨fun pid P y => by simpa only [Books.seat, pools] using h.pools pid P y, fun _ _ _ y => sent ▸ h.committed _ _ _ y,
    fun _ _ _ _ _ _ y => opens ▸ h.opened _ _ _ _ _ _ y, fun d' l' y => ?_⟩
  simp only [Keeper.setList] at y
  by_cases c : d' = d
  · rw [c, upd_self] at y; cases y; exact c ▸ new
  · rw [upd_ne c] at y; exact ⟨(x d' c).1 ▸ (h.lists d' l' y).1, (h.lists d' l' y).2.congr pools (x d' c)⟩
theorem ev_name {r l key} (fine : e.Fine) (hk : β.key = some key) : vaultOn a x₀ g (.name r l) (β, e) =
    ((eval (ora g) (digest fips (.of a key.2) r.msg), nameOf (ora g) (.of a key.2) r l), β, e) := by
  simp only [vault_fine _ _ _ _ _ _ fine, step, hk, Option.elim_some, eval_map, eval_open', naming, eval_bind, eval_pure, eval_H]; rfl
theorem ev_list {r l key Q} (fine : e.Fine) (hk : β.key = some key) (seat : β.seat i r.pid = some Q) :
    let V := vaultOn a x₀ g (.list i r l) (β, e); let d := nameOf (ora g) (.of a key.2) r l
    let L : Listed (Ask .three Γ) := ⟨r.pid, eval (ora g) (digest fips (.of a key.2) r.msg), l, r⟩
    V = (0, β, { e with odd := True }) ∨ SameList β i d L ∧ ∃ live e', Calmly e e' ∧
      V = (eval (ora g) (own Q.p fun c => halfOf r.pid Q.S d c Q.p), { β with lists := update β.lists (i, d) (some L), live := live }, e') := by
  have blind (d) : eval (seen0 g) (own Q.p fun c => halfOf r.pid Q.S d c Q.p) = eval (ora g) (own Q.p fun c => halfOf r.pid Q.S d c Q.p) := by
    simp only [eval_own, eval_halfOf, blind_stream]
  simp only [vault_fine _ _ _ _ _ _ fine, step, hk, seat, list, eval_bind, eval_open', naming, eval_pure, eval_H, plain, Bool.false_eq_true, if_false]
  rw [show ora g (.inr (.inl (.list r.pid r.S r.approvers r.w (eval (ora g) (digest fips (.of a key.2) r.msg)) (l.map fun x => (x.j, x.ct))))) =
    nameOf (ora g) (.of a key.2) r l from rfl, ev_if]
  split_ifs with s
  · simp only [eval_bind, eval_map, eval_run, blind, eval_pure]; refine .inr ⟨s, _, _, ?_, rfl⟩; exact ⟨⟨fine.1, fine.2⟩, rfl, rfl⟩
  · simp only [eval_bind, eval_pure, eval_map, eval_run, blind]; refine .inr ⟨s, β.live, _, ?_, rfl⟩; exact ⟨⟨fine.1, fine.2⟩, rfl, rfl⟩
  · exact .inl rfl
theorem good_list (h : Rel g a x₀ β e σ) (i r) : Good g a x₀ (eval (ora g) (Three.answer a x₀ (.list i r) σ))
    (onHost (vaultOn a x₀ g) (Clerk.answer (.list i r) (stripS σ)) (β, e)) := by
  have kept := h.kept i
  have no : Good (α := Option (Fin 3 → Key)) g a x₀ (none, σ) ((none, { stripS σ with keepers := update (stripS σ).keepers i (strip (σ.keepers i)) }), β, e) :=
    .inr (.inr ⟨rfl, by rw [show strip (σ.keepers i) = (stripS σ).keepers i from rfl, update_eq_self], h⟩)
  simp only [Three.answer, Three.list, Clerk.answer, Clerk.State.at, Clerk.list, on_map, on_orElse, on_optionBind, on_need, on_test, on_lift, on_ask, on_optionPure,
    eval_orElse, eval_optionBind, eval_need, eval_up, eval_optionPure, show (stripS σ).keepers i = strip (σ.keepers i) from rfl,
    show (strip (σ.keepers i)).pools = (σ.keepers i).pools from rfl, show (strip (σ.keepers i)).free = (σ.keepers i).free from rfl]
  have none' {pk} (c : ∀ P l, Admits (σ.keepers i) r (fun _ => True) P l → (σ.keepers i).lists (nameOf (ora g) pk r l) ≠ none) :
      eval (ora g) (Ogive.list pk (σ.keepers i) r (fun _ => True) fun d₁ => (⟨d₁, .listed⟩ : After Γ)).run = none := by
    cases y : eval (ora g) (Ogive.list pk (σ.keepers i) r (fun _ => True) fun d₁ => (⟨d₁, .listed⟩ : After Γ)).run with
    | none => rfl
    | some z => obtain ⟨d, P, k⟩ := z; obtain ⟨l, x, rfl, z, -⟩ := (eval_list _ _).1 y; exact absurd z (c _ l x)
  have out (c : ∀ P l, ¬ Admits (σ.keepers i) r (fun _ => True) P l) (pk) := none' (pk := pk) fun P l x => absurd x (c P l)
  cases hP : (σ.keepers i).pools r.pid with
  | none => simp only [out fun P l x => by simp [Admits, hP] at x, Option.bind_none, Option.bind_fun_none]; exact no
  | some P =>
  obtain ⟨k, hk, hs⟩ := h.has_key hP
  obtain ⟨-, J, seat⟩ := kept.pools _ P hP
  simp only [Option.elim_some, hs, Option.bind_some]
  by_cases c₁ : 1 ≤ r.places.length ∧ r.places.length ≤ 64 ∧ r.S = P.S ∧ r.approvers ⊆ univ.image P.S ∧ #r.approvers = Γ.T ∧ r.w = 0
  swap
  · rw [if_neg c₁, out fun P' l x => c₁ (by cases hP.symm.trans x.1; exact ⟨x.2.1.1, x.2.1.2.1, x.2.1.2.2.1, x.2.1.2.2.2.1, x.2.1.2.2.2.2.1, x.2.1.2.2.2.2.2.1⟩)]; exact no
  rw [if_pos c₁]
  simp only [Option.elim_some]
  cases hl : r.places.mapM (σ.keepers i).free with
  | none => rw [out fun P' l x => by cases hl.symm.trans x.2.2.1]; exact no
  | some l =>
  simp only [Option.elim_some]
  by_cases c₂ : r.places.Nodup ∧ ∀ x ∈ r.places, ∃ P' ∈ (σ.keepers i).pools x.1, P'.S = P.S
  swap
  · rw [if_neg c₂, out fun P' l x => c₂ (by cases hP.symm.trans x.1; exact x.2.2.2)]; exact no
  rw [if_pos c₂]
  have adm : Admits (σ.keepers i) r (fun _ => True) P l := ⟨hP, ⟨c₁.1, c₁.2.1, c₁.2.2.1, c₁.2.2.2.1, c₁.2.2.2.2.1, c₁.2.2.2.2.2, trivial⟩, hl, c₂⟩
  simp only [Option.elim_some, ev_name h.fine hk, strip, Option.map_eq_none_iff]
  by_cases c₃ : (σ.keepers i).lists (nameOf (ora g) (.of a (vector a.2 (allOf k x₀))) r l) = none
  swap
  · rw [if_neg c₃, none' fun P' l' x => by cases hl.symm.trans x.2.2.1; exact c₃]; exact no
  rw [if_pos c₃, (eval_list _ _).2 ⟨l, adm, rfl, c₃, rfl⟩]
  simp only [Option.elim_some, Option.bind_some]
  rcases ev_list (g := g) (a := a) (x₀ := x₀) (l := l) h.fine hk seat with ev | ⟨s, live, e', calm, ev⟩ <;> rw [ev]
  · exact .inr (.inl trivial)
  generalize nameOf (ora g) (.of a (vector a.2 (allOf k x₀))) r l = d at *
  generalize eval (ora g) (digest fips (.of a (vector a.2 (allOf k x₀))) r.msg) = mu at *
  have ag (y) (c : y ≠ (i, d)) : Agree β { β with lists := update β.lists (i, d) (some ⟨r.pid, mu, l, r⟩), live := live } e e' y :=
    ⟨upd_ne c .., rfl, rfl, by rw [calm.2.1], by rw [calm.2.2]⟩
  have at' (y) (L) (x : update β.lists (i, d) (some ⟨r.pid, mu, l, r⟩) y = some L) : y = (i, d) ∧ L = ⟨r.pid, mu, l, r⟩ ∨ y ≠ (i, d) ∧ β.lists y = some L := by
    by_cases c : y = (i, d)
    · rw [c, upd_self] at x; exact .inl ⟨c, (Option.some.inj x).symm⟩
    · rw [upd_ne c] at x; exact .inr ⟨c, x⟩
  rw [← hs]
  suffices rel : Rel g a x₀ { β with lists := update β.lists (i, d) (some ⟨r.pid, mu, l, r⟩), live := live } e'
      { σ with keepers := update σ.keepers i ((σ.keepers i).listed r d mu l ⟨d, .listed⟩), log := ⟨i, d, r⟩ :: σ.log } by
    refine .inr (.inr ⟨rfl, Eq.trans ?_ (strip_at σ i ((σ.keepers i).listed r d mu l ⟨d, .listed⟩) (⟨i, d, r⟩ :: σ.log)).symm, rel⟩)
    have := strip_setList (σ.keepers i) d (some ⟨r.pid, mu, l, d, .listed⟩)
    simp only [strip, Keeper.listed, Keeper.setList, Keeper.mk.injEq, true_and] at this ⊢; rw [this]; rfl
  refine ⟨calm.1, h.key, h.making, h.keyed, fun j d' r' => ?_, fun j j' d' L L' x y => ?_, fun y L x => ?_, fun y x => ?_, fun j => ?_⟩
  · refine List.mem_cons.trans ⟨fun x => ?_, fun ⟨L, x, y⟩ => ?_⟩
    · rcases x with x | x
      · cases x; exact ⟨_, upd_self .., rfl⟩
      · obtain ⟨L, x, y⟩ := (h.log _ _ _).1 x
        exact ⟨L, (upd_ne (fun c => by rw [c, s.1] at x; cases x) ..).trans x, y⟩
    · rcases at' _ _ x with ⟨c, rfl⟩ | ⟨_, x⟩
      · cases c; cases y; exact .inl rfl
      · exact .inr ((h.log _ _ _).2 ⟨L, x, y⟩)
  · rcases at' _ _ x with ⟨c, rfl⟩ | ⟨_, x⟩ <;> rcases at' _ _ y with ⟨c', rfl⟩ | ⟨_, y⟩
    · rfl
    · cases c; exact (s.2 _ _ y).symm
    · cases c'; exact s.2 _ _ x
    · exact h.same _ _ _ _ _ x y
  · rcases at' _ _ x with ⟨c, rfl⟩ | ⟨_, x⟩
    · cases p : β.pools r.pid with
      | none => simp [Books.seat, p] at seat
      | some => rfl
    · exact h.seated _ _ x
  · have c : y ≠ (i, d) := fun c => by rw [c] at x; cases (upd_self ..).symm.trans x
    rw [calm.2.2]; exact h.empty y ((ag y c).1 ▸ x)
  · by_cases c : j = i
    · subst c; dsimp only; rw [upd_self]
      have := kept.setList (β' := { β with lists := update β.lists (j, d) (some ⟨r.pid, mu, l, r⟩), live := live }) (e' := e') (d := d)
        (l := ⟨r.pid, mu, l, d, .listed⟩) rfl rfl rfl (fun d' c => ag _ fun x => c (congrArg Prod.snd x))
        ⟨⟨r, upd_self ..⟩, rfl, by rw [calm.2.2]; exact (h.empty _ s.1).1, by dsimp only; exact (h.empty _ s.1).2⟩
      exact ⟨this.pools, this.committed, this.opened, by simpa only [Keeper.listed] using this.lists⟩
    · dsimp only; rw [upd_ne c]; exact (h.kept j).agree rfl rfl rfl fun d' => ag _ fun x => c (congrArg Prod.fst x)
/-- A listed party has its list and its pool in the books. -/
theorem Rel.at (h : Rel g a x₀ β e σ) {L} (x : β.lists (i, d) = some L) : ∃ Q, β.seat i L.pid = some Q ∧ β.at i d = some (L, Q) := by
  obtain ⟨P, p⟩ := Option.isSome_iff_exists.1 (h.seated _ _ x)
  exact ⟨_, by rw [Books.seat, p]; rfl, by simp only [Books.at, x, Books.seat, Option.bind_eq_bind, Option.bind_some, p]; rfl⟩
theorem fits_reclaim (h : Rel g a x₀ β e σ) (i d value) : Fits g a x₀ σ i (reclaim (σ.keepers i) d value)
    (onHost (vaultOn a x₀ g) (Clerk.reclaim i (strip (σ.keepers i)) d value) (β, e)) := by
  have kept := h.kept i
  have fit (e') (c : Calmly e e') {k} (own : Kept g β e i k) : Rel g a x₀ β e' { σ with keepers := update σ.keepers i k } :=
    h.update c.1 rfl rfl rfl (c.2.2 ▸ h.empty) (fun j _ => (h.kept j).agree rfl rfl rfl fun _ => ⟨rfl, rfl, rfl, by rw [c.2.1], by rw [c.2.2]⟩)
      (own.agree rfl rfl rfl fun _ => ⟨rfl, rfl, rfl, by rw [c.2.1], by rw [c.2.2]⟩)
  have no (e') (c : Calmly e e') : Fits (α := Option Unit) g a x₀ σ i (none, (σ.keepers i).setList d none) ((none, (strip (σ.keepers i)).setList d none), β, e') :=
    .inr ⟨rfl, (strip_setList _ d none).symm, fit e' c (kept.setList_none _)⟩
  simp only [reclaim, Clerk.reclaim, show (strip (σ.keepers i)).lists d = ((σ.keepers i).lists d).map stripL from rfl]
  cases hl : (σ.keepers i).lists d with
  | none => exact no e ⟨h.fine, rfl, rfl⟩
  | some l =>
  obtain ⟨⟨r, x⟩, st⟩ := kept.lists d l hl
  obtain ⟨pid, mu, places, pb, ph⟩ := l
  cases ph with
  | listed | scored => exact no e ⟨h.fine, rfl, rfl⟩
  | released sealed called =>
  obtain ⟨c, lb, real, s⟩ := st
  obtain ⟨Q, -, q⟩ := h.at x
  simp only [Option.map_some, stripL, turn, on_map, on_ask, vault_fine _ _ _ _ _ _ h.fine, step, q, Option.elim_some, shows]
  have calm : Calmly e { e with shown := (i, d) :: e.shown } := ⟨⟨h.fine.1, h.fine.2⟩, rfl, rfl⟩
  rcases s with s | s <;> by_cases m : value = sealed
  · simp only [s, Option.isSome_none, Bool.false_eq_true, if_false, eval_bind, eval_sec, plainAns, lb, Option.elim_some, ← real _ _ q, m, decide_true, if_true]
    exact .inl trivial
  · simp only [s, Option.isSome_none, Bool.false_eq_true, if_false, eval_bind, eval_sec, plainAns, lb, Option.elim_some, ← real _ _ q, m, decide_false, eval_pure]
    exact no _ calm
  · simp only [s, Option.isSome_some, if_true, eval_pure, m]
    exact .inr ⟨rfl, by rw [strip_release, strip_setList]; rfl, fit _ (by exact ⟨⟨h.fine.1, h.fine.2⟩, rfl, rfl⟩) ((kept.setList_none _).release _)⟩
  · simp only [s, Option.isSome_some, if_true, eval_pure, Option.some.injEq, m, Ne.symm m, if_false, Bool.false_eq_true]
    exact no _ calm
end Ogive.Three.Proof.RealStep
