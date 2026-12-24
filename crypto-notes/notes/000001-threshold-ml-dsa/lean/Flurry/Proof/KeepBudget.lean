import Flurry.Proof.KeepBase
import Common.MLDSA
import Common.Basic
/-! # Keeping: each move is a move of the budget machine for its key id, and no move for the others -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function Budget
variable {G : Setting} {s : Mem G} {kid : Dig} {l : Fin 128}

theorem Mem.openingOf_mem (h : ∀ e ∈ s.opened, ∀ e' ∈ s.opened, e.2.1 = e'.2.1 → e.2.2 = e'.2.2) {j e}
    (m : (j, kid, e) ∈ s.opened) : s.openingOf kid = some e := by
  unfold Mem.openingOf
  cases f : s.opened.find? fun e => e.2.1 = kid with
  | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.1 f _ m)
  | some x =>
    have := h x (List.mem_of_find?_eq_some f) _ m (by simpa using List.find?_some f)
    simp [this]
theorem Mem.Base.board_D (h : s.Base) {j e} (m : (j, kid, e) ∈ s.opened) : (s.board kid).D = e.D := by
  simp [Mem.board, Mem.openingOf_mem h.opened.2.2.1 m]
theorem Mem.Base.board_key (h : s.Base) {κ k} (hk : s.keys κ = some k) : (s.board k.kid).D = k.D := by
  obtain ⟨-, -, -, -, -, -, ⟨e, m, g, -⟩, -⟩ := h.keys κ k hk
  rw [h.board_D m, g.2.1]
theorem Mem.mem_proj {j} : j ∈ (s.proj kid l).opened ↔ s.Opened kid j := by
  simp only [Mem.proj, List.mem_map, List.mem_filter, decide_eq_true_eq, Mem.Opened]
  exact ⟨fun ⟨⟨_, _, e⟩, ⟨m, rfl⟩, rfl⟩ => ⟨e, m⟩, fun ⟨e, m⟩ => ⟨_, ⟨m, rfl⟩, rfl⟩⟩
theorem Mem.Base.whole_iff (h : s.Base) {κ k} (hk : s.keys κ = some k) :
    (s.proj k.kid l).Whole (s.board k.kid) ↔ ∀ j ∈ k.D \ G.C, s.Opened k.kid j := by
  unfold State.Whole; rw [h.board_key hk]; exact forall₂_congr fun _ _ => Mem.mem_proj
theorem Mem.proc_some {κ k} (hk : s.keys κ = some k) : (s.proj k.kid l).procs κ = some (k.proc l) := by
  simp [Mem.proj, Mem.proc, hk]
theorem proc_same (f : ℕ → Option (Key G)) (p : ℕ) (k : Key G) :
    (fun q => (update f p (some k) q).bind fun x => if x.kid = k.kid then some (x.proc l) else none) =
      update (fun q => (f q).bind fun x => if x.kid = k.kid then some (x.proc l) else none) p (some (k.proc l)) := by
  funext q; by_cases e : q = p
  · subst e; simp
  · simp [update_of_ne e]
theorem proc_other (f : ℕ → Option (Key G)) (p : ℕ) (k : Key G) (hk : k.kid ≠ kid) (hp : ∀ x, f p = some x → x.kid ≠ kid) :
    (fun q => (update f p (some k) q).bind fun x => if x.kid = kid then some (x.proc l) else none) =
      fun q => (f q).bind fun x => if x.kid = kid then some (x.proc l) else none := by
  funext q; by_cases e : q = p
  · subst e
    cases g : f q with
    | none => simp [hk]
    | some x => simp [hk, hp x g]
  · simp [update_of_ne e]
theorem State.ext' {n : ℕ} {I V : Type} {a b : State n I V} (h1 : a.procs = b.procs) (h2 : a.opened = b.opened)
    (h3 : a.invited = b.invited) (h4 : a.gifts = b.gifts) (h5 : a.bound = b.bound) (h6 : a.settled = b.settled) : a = b := by
  cases a; cases b; simp_all
theorem inv_of {n : ℕ} {I V : Type} {B : Board n I} {X} {a b : State n I V} (h : Budget.Inv B X b) (h1 : a.procs = b.procs)
    (h2 : a.opened = b.opened) (h3 : a.invited = b.invited) (h4 : a.gifts = b.gifts) (h5 : a.bound = b.bound)
    (h6 : a.settled = b.settled) : Budget.Inv B X a := State.ext' h1 h2 h3 h4 h5 h6 ▸ h
theorem peak_pos (hP : 0 < G.P) : 0 < G.P * 2 ^ 32 := by positivity
theorem cost_board (ct : Request G) : cost (s.board kid) all ct (s.board kid).E = charge (G.P * 2 ^ 32) (#ct.S - G.T + 1) := by
  simp only [cost, Mem.board, if_true]
theorem board_step (hC : #G.C < G.T) (hP : 0 < G.P) {t : State G.N (Request G) Dig} (h : Budget.Inv (s.board kid) G.C t) (m)
    (ok : Ok (s.board kid) all t m) : Budget.Inv (s.board kid) G.C (next (s.board kid) all t m) :=
  h.step subset_rfl hC (peak_pos hP) m ok
/-- A change of a held key, read for each key id. -/
theorem sound_rekey (hC : #G.C < G.T) (hP : 0 < G.P) (h : s.Sound) {s' : Mem G} {κ k k'} (hk : s.keys κ = some k)
    (hk' : s'.keys = update s.keys κ (some k')) (e : k'.kid = k.kid) (ho : s'.opened = s.opened) (hi : s'.invited = s.invited)
    (hg : ∀ kid ≠ k.kid, (s'.proj kid l).gifts = (s.proj kid l).gifts ∧ (s'.proj kid l).bound = (s.proj kid l).bound ∧
      (s'.proj kid l).settled = (s.proj kid l).settled)
    (m : Move G.N (Request G) Dig) (ok : Ok (s.board k.kid) all (s.proj k.kid l) m)
    (nx : next (s.board k.kid) all (s.proj k.kid l) m =
      { (s.proj k.kid l).put κ (k'.proc l) with
        gifts := (s'.proj k.kid l).gifts, bound := (s'.proj k.kid l).bound, settled := (s'.proj k.kid l).settled }) :
    Budget.Inv (s'.board kid) G.C (s'.proj kid l) := by
  have hb : s'.board kid = s.board kid := by simp only [Mem.board, Mem.openingOf, ho]
  rw [hb]
  by_cases c : kid = k.kid
  · subst c
    have := board_step hC hP (h.2.2 k.kid l) m ok
    rw [nx] at this
    refine inv_of this ?_ ?_ hi rfl rfl rfl
    · show (fun q => (s'.keys q).bind _) = _
      rw [hk', ← e]; exact proc_same s.keys κ k'
    · show List.map _ (List.filter _ s'.opened) = _
      rw [ho]; rfl
  · refine (State.ext' ?_ ?_ hi (hg kid c).1 (hg kid c).2.1 (hg kid c).2.2 : s'.proj kid l = s.proj kid l) ▸ h.2.2 kid l
    · show (fun q => (s'.keys q).bind _) = _
      rw [hk']; exact proc_other s.keys κ k' (e ▸ Ne.symm c) fun x hx => by rw [hk] at hx; cases hx; exact Ne.symm c
    · show List.map _ (List.filter _ s'.opened) = _
      rw [ho]; rfl
/-- Before a party opens under `kid`, the machine for `kid` is at its start. -/
theorem Mem.Base.unopened (h : s.Base) (h' : s.Agreed) (n : ∀ j e, (j, kid, e) ∉ s.opened) (B : Board G.N (Request G)) :
    Budget.Inv B G.C (s.proj kid l) := by
  have rev {i r msg ct} (m : (i, r, msg, ct) ∈ s.revealed) : r.kid ≠ kid := fun c => by
    obtain ⟨-, -, -, -, -, ⟨grp, ds, f⟩, -⟩ := h.revealed.2 i r msg ct m
    obtain ⟨e, y, -⟩ := h.finished i grp r ds f; exact n i e (c ▸ y)
  refine (State.ext' ?_ ?_ rfl ?_ ?_ ?_ : s.proj kid l = { State.start with invited := s.invited }) ▸
    (inv_start.invite s.invited (List.nil_subset _))
  · funext p
    show (s.keys p).bind _ = none
    cases g : s.keys p with
    | none => rfl
    | some k =>
      obtain ⟨-, -, -, -, -, -, ⟨e, m, -⟩, -⟩ := h.keys p k g
      exact if_neg fun c => n _ e (c ▸ m)
  · refine List.map_eq_nil_iff.2 (List.filter_eq_nil_iff.2 ?_)
    rintro ⟨j, _, e⟩ m c; obtain rfl := of_decide_eq_true c; exact n j e m
  · refine List.filterMap_eq_nil_iff.2 ?_
    rintro ⟨x, i, j, _ | _⟩ m
    · obtain ⟨i, o, y⟩ := h.given _ m; exact if_neg fun c : x = kid => n i o (c ▸ y)
    · rfl
  · refine List.map_eq_nil_iff.2 (List.filter_eq_nil_iff.2 ?_)
    rintro ⟨i, r, msg, ct⟩ m c; exact rev m (of_decide_eq_true c)
  · refine List.map_eq_nil_iff.2 (List.filter_eq_nil_iff.2 ?_)
    rintro ⟨i, ct, e⟩ m c
    obtain ⟨r, msg, y⟩ := h.answered.2 i ct (h'.charged ▸ List.mem_map_of_mem (f := fun e => (e.1, e.2.1)) m)
    exact rev y ((h.revealed.2 _ _ _ _ y).1.symm.trans (of_decide_eq_true c))
theorem sound_open (hC : #G.C < G.T) (hP : 0 < G.P) (h : s.Sound) {o e a kid sum} (ha : s.offers o = some a) (h1 : a.i ∈ e.D)
    (g : ∀ x ∈ s.opened, x.2.1 = kid → x.2.2 = e ∧ x.1 ≠ a.i) {s' : Mem G} (b : s'.Base)
    (hk : s'.keys = update s.keys o
      (some ⟨e, a.i, kid, true, a.sent.2, sum, none, false, fun _ => initial G.T (G.row #e.D).B #e.D, none⟩))
    (ho : s'.opened = (a.i, kid, e) :: s.opened) (hi : s'.invited = s.invited) (hg : s'.given = s.given)
    (hr : s'.revealed = s.revealed) (hc : s'.charged = s.charged) (kid' : Dig) (l : Fin 128) :
    Budget.Inv (s'.board kid') G.C (s'.proj kid' l) := by
  by_cases c : kid' = kid
  · subst c
    have hD : (s'.board kid').D = e.D := b.board_D (ho ▸ List.mem_cons_self)
    have pre : Budget.Inv (s'.board kid') G.C (s.proj kid' l) := by
      by_cases n : ∃ j x, (j, kid', x) ∈ s.opened
      · obtain ⟨j, x, m⟩ := n
        obtain rfl : x = e := (g _ m rfl).1
        have : s'.board kid' = s.board kid' := by
          simp only [Mem.board, Mem.openingOf_mem h.1.opened.2.2.1 m,
            Mem.openingOf_mem b.opened.2.2.1 (ho ▸ List.mem_cons_self)]
        exact this ▸ h.2.2 kid' l
      · exact h.1.unopened h.2.1 (fun j x m => n ⟨j, x, m⟩) _
    have := board_step hC hP pre (.open o a.i) ⟨hD ▸ h1, (h.1.offers o a ha).2.1,
      fun _ m => let ⟨x, y⟩ := Mem.mem_proj.1 m; (g _ y rfl).2 rfl⟩
    refine inv_of this ?_ ?_ hi ?_ ?_ ?_
    · show (fun q => (s'.keys q).bind _) = update (s.proj kid' l).procs o
        (some ⟨a.i, initial G.T (G.row #(s'.board kid').D).B #(s'.board kid').D, false, none⟩)
      rw [hk, hD]; exact proc_same s.keys o
        ⟨e, a.i, kid', true, a.sent.2, sum, none, false, fun _ => initial G.T (G.row #e.D).B #e.D, none⟩
    · show List.map _ (List.filter _ s'.opened) = _
      rw [ho]; simp [next, Mem.proj]
    · show List.filterMap _ s'.given = _
      rw [hg]; rfl
    · show List.map _ (List.filter _ s'.revealed) = _
      rw [hr]; rfl
    · show List.map _ (List.filter _ s'.charged) = _
      rw [hc]; rfl
  · have hb : s'.board kid' = s.board kid' := by
      simp only [Mem.board, Mem.openingOf, ho]; rw [List.find?_cons_of_neg (by simpa using Ne.symm c)]
    rw [hb]
    refine (State.ext' ?_ ?_ hi ?_ ?_ ?_ : s'.proj kid' l = s.proj kid' l) ▸ h.2.2 kid' l
    · show (fun q => (s'.keys q).bind _) = _
      rw [hk]; exact proc_other s.keys o _ (Ne.symm c) fun x hx => by simp [(h.1.offers o a ha).2.2.1] at hx
    · show List.map _ (List.filter _ s'.opened) = _
      rw [ho, List.filter_cons_of_neg (by simpa using Ne.symm c)]; rfl
    · show List.filterMap _ s'.given = _
      rw [hg]; rfl
    · show List.map _ (List.filter _ s'.revealed) = _
      rw [hr]; rfl
    · show List.map _ (List.filter _ s'.charged) = _
      rw [hc]; rfl
theorem sound_enter (hC : #G.C < G.T) (hP : 0 < G.P) (h : s.Sound) {k : Key G} {nu} (h1 : s.Opened k.kid k.i) (h2 : nu ∉ s.invited)
    (h3 : ∀ l, k.proc l = ⟨k.i, 0, true, some nu⟩) (n : ℕ) (kid : Dig) (l : Fin 128) :
    let s' : Mem G := { s with next := n, invited := nu :: s.invited, keys := update s.keys s.next (some k) }
    Budget.Inv (s'.board kid) G.C (s'.proj kid l) := by
  intro s'
  show Budget.Inv (s.board kid) _ _
  by_cases c : kid = k.kid
  · subst c
    have := board_step hC hP (h.2.2 k.kid l) (.enter s.next k.i nu) ⟨Mem.mem_proj.2 h1, fun _ => h2⟩
    refine inv_of this ?_ rfl rfl rfl rfl rfl
    exact (proc_same s.keys s.next k).trans (h3 l ▸ rfl)
  · refine (State.ext' ?_ rfl rfl rfl rfl rfl : s'.proj kid l = { s.proj kid l with invited := nu :: s.invited }) ▸
      (h.2.2 kid l).invite _ (List.subset_cons_self ..)
    exact proc_other s.keys s.next k (Ne.symm c) fun x hx => by simp [h.1.fresh_keys] at hx
end Flurry
