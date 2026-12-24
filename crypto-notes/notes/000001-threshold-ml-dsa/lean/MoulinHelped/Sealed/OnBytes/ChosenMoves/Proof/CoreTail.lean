import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreInner
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Sealed.OnBytes.Core (Passes' echoIn madeBy scriptOf lockAt sendP eval_send eval_hear took_clear took_stop clears_late clears_early sent_tags next_party)

/-! # Rounds 7 to 9 of a resharing read the fitted entries of new parties alone -/
variable {t : Task G} {i : Party G} {g : Fix G} {o o' : Origin G} {σ σ' : Streams G} {H H' : Path G}
theorem trails_mono {d d'} (h : Trails t d) (le : d ≤ d') : Trails t d' := ⟨h.1, h.2.trans le⟩
theorem gist_length : (gist t H).length = H.length := by induction H with | nil => rfl | cons e H ih => simp [gist, ih]
theorem gist_plain (h : ¬ Trails t (H.length + 1)) : gist t H = H := by
  induction H with
  | nil => rfl
  | cons e H ih => rw [gist, if_neg (show ¬ Trails t (H.length + 2) from h), ih fun u => h (trails_mono u (by simp))]
theorem gist_batch (b : isBatch t) : gist t H = H := gist_plain fun u => by cases t <;> first | exact Bool.noConfusion u.1 | cases b
theorem gist_short (h : H.length ≤ 4) : gist t H = H := gist_plain fun u => by have := u.2; omega
theorem gist_cons {e} : gist t (e :: H) = (if Trails t (H.length + 2) then (pared t (H.length + 2) e.1, 0, 0) else e) :: gist t H := rfl
theorem gist_suffix (h : H' <:+ H) : gist t H' <:+ gist t H := by
  induction H with
  | nil => rw [List.eq_nil_of_suffix_nil h]
  | cons e H ih =>
    rcases List.suffix_cons_iff.1 h with rfl | h
    exacts [List.suffix_refl _, (ih h).trans (List.suffix_cons ..)]
theorem pared_pared (d r) : pared t d (pared t d r) = pared t d r := by
  unfold pared; split_ifs
  · congr 1; funext j; simp only [only]; split_ifs <;> rfl
  · rfl
theorem gist_gist : gist t (gist t H) = gist t H := by
  induction H with
  | nil => rfl
  | cons e H ih => rw [gist_cons, gist_cons, gist_length, ih]; split_ifs; exacts [by rw [pared_pared], rfl]
theorem gist_of_suffix (h : H' <:+ gist t H) : gist t H' = H' := by
  induction H with
  | nil => rw [List.eq_nil_of_suffix_nil h]; rfl
  | cons e H ih =>
    rcases List.suffix_cons_iff.1 h with rfl | h
    exacts [gist_gist (H := e :: H), ih h]
/-- A suffix that lies before reply 6 is a suffix of the path itself. -/
theorem suffix_of_gist (h : gist t H' <:+ gist t H) (n : ¬ Trails t (H'.length + 1)) : H' <:+ H := by
  rw [gist_plain n] at h
  induction H with
  | nil => exact h
  | cons e H ih =>
    rcases List.suffix_cons_iff.1 h with u | h
    · have len : H'.length = (e :: H).length := by rw [u, ← gist_cons, gist_length]
      rw [u, ← gist_cons, gist_plain (len ▸ n)]
    · exact (ih h).trans (List.suffix_cons ..)
/-- The steps after the message read the entries of S alone, and fail unless these fit the degree f. -/
def Listed (S : Finset (Party G)) (f : ℕ) (k : Broadcast G → (Party G → Vals) → PostCommit G α) : Prop :=
  ∀ r l, (k r l ≠ .fail → (fit G.point S f l).isSome) ∧ ∀ r', k r' (only S l) = k r l
def Reads (t : Task G) : ℕ → PostCommit G α → Prop
  | _, .done _ => True
  | _, .fail => True
  | n, .send m k => (4 ≤ n → n < 8 → Listed t.receivers (t.degree true) k ∧ m.spread = false ∧ ∀ o a b, (m.body o).entry a = (m.body o).entry b) ∧
      ∀ r l, Reads t (n + 1) (k r l)
  | n, .ask _ k => ∀ y, Reads t n (k y)
theorem Reads.stow {n} {p : PostCommit G α} (h : Reads t n p) (ω own) : Reads t n (stow ω own p).1 := by
  induction p with
  | ask x k ih =>
    by_cases c : ∃ key share, x = .store key share
    · obtain ⟨key, share, rfl⟩ := c
      rw [stow_store]; exact ih () (h ())
    · rw [stow_ask _ fun a b e => c ⟨a, b, e⟩]; exact ih _ (h _)
  | _ => exact h
theorem fitted_only (S : Finset (Party G)) (f l) : (fitted S f (only S l) : PostCommit G _) = fitted S f l := by
  have : (fun c => ∀ j ∈ S, only S l j = curve f c (G.point j)) = fun c => ∀ j ∈ S, l j = curve f c (G.point j) :=
    funext fun c => propext (forall₂_congr fun j m => by rw [only, if_pos m])
  simp only [fitted, fit, this]
theorem listed_fitted (S : Finset (Party G)) (f) (k : (ℕ → Vals) → PostCommit G α) : Listed S f fun _ l => (fitted S f l).bind k := fun r l =>
  ⟨fun u => by
    cases e : fit G.point S f l
    exacts [(u (by simp only [fitted, e]; rfl)).elim, rfl], fun _ => by simp only [fitted_only]⟩
theorem reads_finish {S key ρ} (hi : i ∈ G.members ρ) (rid) : Reads (.reshare S key ρ) 3 (finish i (.reshare S key ρ) rid) := by
  have e : (require (i ∈ (Task.reshare S key ρ : Task G).receivers) : PostCommit G Unit) = .done () := if_pos hi
  have te : (Task.reshare S key ρ : Task G).testers = (Task.reshare S key ρ : Task G).receivers := if_neg (ne_empty_of_mem hi)
  have as {A B C : Type} (p : PostCommit G A) (f : A → PostCommit G B) (h : B → PostCommit G C) : (p.bind f).bind h = p.bind fun a => (f a).bind h := by
    induction p with
    | done => rfl
    | fail => rfl
    | send m k ih => exact congrArg _ (funext₂ ih)
    | ask x k ih => exact congrArg _ (funext ih)
  simp only [finish, resharing, tagTest, MoulinHelped.listing, exchange, Functor.map, bind, pure, PartySteps.bind, comp, e, te, as]
  refine ⟨fun u => by omega, fun _ _ => ⟨fun _ _ => ⟨listed_fitted _ _ _, rfl, fun _ _ _ => rfl⟩, fun _ l₁ => ?_⟩⟩
  rcases fitted_cases (Task.reshare S key ρ : Task G).receivers ((Task.reshare S key ρ : Task G).degree true) l₁ with u | ⟨c₁, u⟩ <;> simp only [u, PartySteps.bind]
  · trivial
  refine ⟨fun _ _ => ⟨listed_fitted _ _ _, rfl, fun _ _ _ => rfl⟩, fun _ l₂ => ?_⟩
  rcases fitted_cases (Task.reshare S key ρ : Task G).receivers ((Task.reshare S key ρ : Task G).degree true) l₂ with u | ⟨c₂, u⟩ <;> simp only [u, PartySteps.bind]
  · trivial
  refine ⟨fun _ _ => ⟨listed_fitted _ _ _, rfl, fun _ _ _ => rfl⟩, fun _ l₃ => ?_⟩
  rcases fitted_cases (Task.reshare S key ρ : Task G).receivers ((Task.reshare S key ρ : Task G).degree true) l₃ with u | ⟨c₃, u⟩ <;> simp only [u, PartySteps.bind]
  · trivial
  refine ⟨fun _ _ => ⟨listed_fitted _ _ _, rfl, fun _ _ _ => rfl⟩, fun _ l₄ => ?_⟩
  rcases fitted_cases (Task.reshare S key ρ : Task G).receivers ((Task.reshare S key ρ : Task G).degree true) l₄ with u | ⟨c₄, u⟩ <;> simp only [u, PartySteps.bind]
  · trivial
  rcases require_cases (G := G) (wide (c₄ 0) = 0) with u | u <;> simp only [u, PartySteps.bind]
  · trivial
  exact fun _ => ⟨fun _ u => by omega, fun _ _ _ => trivial⟩
variable (rs : o.t matches .reshare ..) (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) (nd : ¬ Departs o.x.i o.t)
theorem not_batch (rs : t matches .reshare ..) : ¬ isBatch t := by cases t <;> first | exact Bool.noConfusion rs | exact Bool.false_ne_true
include rs ok mem nd
theorem reads_at (s : Goes g o σ H) : ∀ p ∈ headOf (keyRun g o σ H).2.1, Reads o.t (H.length + 1) p := by
  have kb := not_batch rs
  induction H with
  | nil => intro p u; have := (s.head kb ok mem).1 (by rw [u]; rfl); have := lock_lt o.t; simp at *; omega
  | cons e H ih =>
    intro p u
    have hd := s.tail.head kb ok mem; have hn := s.head kb ok mem
    rcases key_step (e := e) kb mem s.tail (s.tail.cases kb ok mem) with w | w | ⟨-, ⟨own, w₁, w₂⟩ | ⟨x, m, k, -, w₁, w₂⟩⟩
    · obtain ⟨b, s⟩ := s; rw [w.1] at s; cases s
    · simp [headOf, w.1 0] at u
    · cases w₂.symm.trans u
      have a := mt hd.2 (by rw [w₁]; nofun); have b := hn.1 (by rw [w₂]; rfl)
      obtain ⟨t, x, _⟩ := o
      cases t <;> first | cases rs | skip
      have : (e :: H).length + 1 = 3 := by simp only [lockK, List.length_cons] at *; omega
      rw [this]; exact (reads_finish (by_contra fun n => nd ⟨rfl, n⟩) _).stow ..
    · cases (w₂ nd).1.symm.trans u
      exact ((ih s.tail _ w₁).2 _ _).stow ..
/-- The last message and the steps after it, in rounds 5 to 8. -/
theorem tail_form (s : Goes g o σ H) (lo : 3 ≤ H.length) (hi : H.length < 7) : ∃ c m k, (keyRun g o σ H).2.1.phases 0 = some c ∧ c.party = o.x.i ∧ c.wait = some k ∧
    c.log.head? = some (m, m.body c.own) ∧ (keyRun g o σ H).1.1 = .sent (m.body c.own) ∧ Listed o.t.receivers (o.t.degree true) k ∧ m.spread = false ∧
    ∀ a b, (m.body c.own).entry a = (m.body c.own).entry b := by
  rcases s.cases (not_batch rs) ok mem with ⟨-, -, a, m, k, -, -, -, -, -, al, -⟩ | ⟨-, a, c, m, k, -, -, -, p, -, -, w, hd, sent, -⟩
  · have := al.1.le; have : lockK o.t = 2 := by obtain ⟨t, _⟩ := o; cases t <;> first | rfl | cases rs
    omega
  obtain ⟨a₁, a₂, a₃⟩ := (reads_at rs ok mem nd s (.send m k) (by simp [headOf, p, w, hd])).1 (by omega) (by omega)
  exact ⟨c, m, k, p, key_owned.2.1 0 c p, w, hd, sent, a₁, a₂, a₃ _⟩
omit nd
omit rs in
theorem stays_on (kb : ¬ isBatch o.t) (s : Goes g o σ H) (lo : 5 ≤ H.length) : ¬ Departs o.x.i o.t := fun d => by have := (s.old kb ok mem d).1; omega
omit rs in
theorem tail_short (kb : ¬ isBatch o.t) (s : Goes g o σ H) (rs : o.t matches .reshare ..) : H.length ≤ 7 := by
  have := (s.stage kb ok mem).2.2.1
  have : writeK o.t = 8 := by obtain ⟨t, _⟩ := o; cases t <;> first | rfl | cases rs
  omega
omit rs ok mem
/-- The two states differ in the transcript after the commit point alone. -/
structure Akin (y y' : ChosenMoves.Moved G) : Prop where
  (out : y'.1 = y.1) (wrote : y'.2.2 = y.2.2) (batch : y'.2.1.batch = y.2.1.batch) (later : ∀ k, y'.2.1.phases (k + 1) = y.2.1.phases (k + 1))
  run : ∃ d, y'.2.1.phases 0 = (y.2.1.phases 0).map ({ · with transcript := d })
theorem Akin.refl (y : ChosenMoves.Moved G) : Akin y y := by
  refine ⟨rfl, rfl, rfl, fun _ => rfl, ?_⟩
  cases y.2.1.phases 0 with
  | none => exact ⟨⟨.keygen 0, []⟩, rfl⟩
  | some c => exact ⟨c.transcript, rfl⟩
theorem Akin.echo {y y' : ChosenMoves.Moved G} (h : Akin y y') : echoOf y'.2.1 = echoOf y.2.1 ∧ lastOf y'.2.1 0 = lastOf y.2.1 0 ∧ ready y'.2.1 = ready y.2.1 := by
  obtain ⟨d, e⟩ := h.run
  unfold echoOf lastOf ready
  rw [e, h.batch]
  cases y.2.1.phases 0 <;> exact ⟨rfl, rfl, rfl⟩
/-- A reply from round 6 on that passes fits, and its bare form leads to the same state. -/
theorem tail_step (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) {e} (s : Goes g o σ (e :: H)) (tr : Trails o.t (H.length + 2)) :
    (fit G.point o.t.receivers (o.t.degree true) e.1.list).isSome ∧ ∀ H₀ v, Goes g o σ H₀ → Akin (keyRun g o σ H) (keyRun g o σ H₀) →
      Akin (keyRun g o σ (e :: H)) (keyRun g o σ ((pared o.t (H.length + 2) e.1, 0, v) :: H₀)) := by
  have kb := not_batch tr.1
  have lo := tr.2
  have nd := stays_on ok mem kb s (by simp only [List.length_cons]; omega)
  have hi := tail_short ok mem kb s tr.1
  obtain ⟨c, m, k, p, pa, w, hd, -, ls, fl, -⟩ := tail_form tr.1 ok mem nd s.tail (by omega) (by simp only [List.length_cons] at hi; omega)
  have rc : o.x.i ∈ o.t.receivers := by_contra fun n => nd ⟨tr.1, n⟩
  have run := key_cons (e := e) s.tail
  rw [replied_late p] at run
  have own : m.lists → e.1.list c.party = (m.body c.own).entry c.party := fun u => by_contra fun n => by
    obtain ⟨b, s⟩ := s
    rw [run] at s
    simp only [Sessions.took, w, hd, fl, Bool.false_eq_true, if_false, if_pos (And.intro u n)] at s; cases s
  have tk {c' : Phase G} (w' : c'.wait = some k) (hd' : c'.log.head? = some (m, m.body c.own)) (pa' : c'.party = c.party) (r : Broadcast G) (h)
      (u : r.list c.party = e.1.list c.party) : Sessions.took c' r h (fun _ _ => true) = some (.inr (k r r.list)) := by
    rw [took_clear fun z v => by cases hd'.symm.trans v; exact ⟨fun x => by simp only [fl, pa', Bool.false_eq_true, if_false, u]; exact own x, fun _ _ => rfl⟩]
    simp [w', hd', fl]
  rw [tk w hd rfl e.1 e.2.1 rfl] at run
  dsimp only at run
  rw [if_neg nd] at run
  refine ⟨(ls e.1 e.1.list).1 fun u => ?_, fun H₀ v s₀ ak => ?_⟩
  · obtain ⟨b, s⟩ := s
    rw [run, u] at s; cases s
  obtain ⟨d, p₀⟩ := ak.run
  rw [p, Option.map_some] at p₀
  have he : pared o.t (H.length + 2) e.1 = { list := only o.t.receivers e.1.list } := if_pos tr
  rw [key_cons s₀, replied_late p₀, tk (c' := { c with transcript := d }) w hd rfl _ _ (by rw [he, pa]; exact if_pos rc), run]
  dsimp only
  rw [if_neg nd, he, (ls e.1 e.1.list).2]
  generalize k e.1 e.1.list = q
  refine ⟨rfl, rfl, ak.batch, fun n => ?_, ⟨o.t, ({ list := only o.t.receivers e.1.list } : Broadcast G) :: d.past⟩, ?_⟩
  · simp only [onwardP, update_of_ne n.succ_ne_zero]; exact ak.later n
  · simp only [onwardP, update_self, Option.map_some, sendP, lateBy]
    cases (stow (ora g) c.own q).1 <;> rfl
/-- A key run on the replies as the game takes them. -/
theorem gist_run (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) (s : Goes g o σ H) : Akin (keyRun g o σ H) (keyRun g o σ (gist o.t H)) := by
  induction H with
  | nil => exact .refl _
  | cons e H ih =>
    by_cases tr : Trails o.t (H.length + 2)
    · have a := ih s.tail
      rw [gist_cons, if_pos tr]
      exact (tail_step ok mem s tr).2 _ _ (let ⟨b, u⟩ := s.tail; ⟨b, by rw [a.out]; exact u⟩) a
    · rw [gist_plain tr]; exact .refl _
theorem Goes.gist (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) (s : Goes g o σ H) : Goes g o σ (gist o.t H) :=
  let ⟨b, u⟩ := s; ⟨b, by rw [(gist_run ok mem s).out]; exact u⟩
/-- Lemma 3 in rounds 7 to 9: two replies that pass and list the same entries for honest new parties have one bare form. -/
theorem pared_eq (hG : G.Ok) (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) (et : o'.t = o.t) (mem' : o'.x.i ∈ everyone o.t) {e e'} (s : Goes g o σ (e :: H))
    (s' : Goes g o' σ' (e' :: H')) (len : H'.length = H.length) (tr : Trails o.t (H.length + 2))
    (u : ∀ k ∈ o.t.receivers \ G.corrupt, e.1.list k = e'.1.list k) : pared o.t (H.length + 2) e.1 = pared o.t (H.length + 2) e'.1 := by
  have f := (tail_step ok mem s tr).1
  have f' := (tail_step (et ▸ ok) (et ▸ mem') s' (by rw [et, len]; exact tr)).1
  rw [et] at f'
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 f
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 f'
  simp only [pared, if_pos tr]
  congr 1; funext j; unfold only; split_ifs with m
  swap; · rfl
  obtain ⟨t, _⟩ := o
  cases t <;> first | cases tr.1 | skip
  rename_i S key ρ
  obtain ⟨mono, few, size⟩ := hG.2 ρ
  have big : G.minBatch ρ ≤ #(G.members ρ) := (size.resolve_left (ne_empty_of_mem m)).2.1
  have count : G.f ρ + 1 ≤ #(G.members ρ \ G.corrupt) := by
    have a := card_sdiff_add_card_inter (G.members ρ) G.corrupt
    have := le_max_right (G.threshold ρ) (2 * G.f ρ + 1); unfold Setup.minBatch at big; omega
  have := fit_agree mono.injOn (fun j _ => (hG.1 j).2) hc sdiff_subset count fun j m => (u j m).trans (fit_spec hc' j (mem_sdiff.1 m).1)
  rw [fit_spec hc j m, fit_spec hc' j m]
  exact sum_congr rfl fun i u => by rw [this i (by simpa [Nat.lt_succ_iff] using u)]
/-- In rounds 5 to 8 a new party lists one entry for all receivers. -/
theorem tail_flat (rs : o.t matches .reshare ..) (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) (nd : ¬ Departs o.x.i o.t) (s : Goes g o σ H) (lo : 3 ≤ H.length)
    (hi : H.length < 7) (a b) : (bodyOf (keyRun g o σ H).1.1).entry a = (bodyOf (keyRun g o σ H).1.1).entry b := by
  obtain ⟨c, m, k, -, -, -, -, sent, -, -, fl⟩ := tail_form rs ok mem nd s lo hi
  rw [sent]; exact fl a b
theorem gist_commons (e : H'.map (·.1) = H.map (·.1)) : (gist t H').map (·.1) = (gist t H).map (·.1) := by
  induction H generalizing H' with
  | nil => rw [List.map_eq_nil_iff.1 e]
  | cons x H ih =>
    obtain ⟨x', H₁, rfl⟩ : ∃ x' H₁, H' = x' :: H₁ := by cases H' <;> simp_all
    obtain ⟨c₁, c₂⟩ := List.cons.inj e
    have len : H₁.length = H.length := by simpa using congrArg List.length c₂
    rw [gist_cons, gist_cons, List.map_cons, List.map_cons, ih c₂, len, show x'.1 = x.1 from c₁]
    split_ifs; exacts [rfl, by rw [show x'.1 = x.1 from c₁]]
theorem gist_bare (r) : gist t ((r, 0, 0) :: H) = (pared t (H.length + 2) r, 0, 0) :: gist t H := by
  rw [gist_cons]; split_ifs with c; exacts [rfl, by rw [pared, if_neg c]]
theorem pared_list {d r l} (m : l ∈ storers t) : (pared t d r).list l = r.list l := by
  unfold pared; split_ifs with c
  · cases t <;> first | exact Bool.noConfusion c.1 | exact if_pos m
  · rfl
theorem gist_eq (h : gist t H <:+ gist t H') (le : H'.length ≤ H.length) : gist t H = gist t H' := h.eq_of_length_le (by rwa [gist_length, gist_length])
theorem gist_le (h : gist t H <:+ gist t H') : H.length ≤ H'.length := by have := h.length_le; rwa [gist_length, gist_length] at this
variable {K : Keys G}
theorem Sent.gist (s : Sent W g K o H) (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) : let H' := gist o.t H
    Sent W g K o H' ∧ msgAt W g K o H' = msgAt W g K o H ∧ wrote g K o H' = wrote g K o H ∧ echoOf (runAt W g K o H').2 = echoOf (runAt W g K o H).2 ∧
      lastOf (runAt W g K o H').2 0 = lastOf (runAt W g K o H).2 0 := by
  by_cases b : isBatch o.t
  · simp only [gist_batch b]; exact ⟨s, trivial, trivial, trivial, trivial⟩
  have s' := (sent_key b).1 s
  have a := gist_run ok mem s'
  simp only [msgAt, run_key b, wrote_key b]
  exact ⟨(sent_key b).2 (s'.gist ok mem), by rw [a.out], a.wrote, a.echo.1, a.echo.2.1⟩
theorem Sent.same (s : Sent W g K o H) (s' : Sent W g K o H') (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) (e : Core.gist o.t H = Core.gist o.t H') :
    msgAt W g K o H = msgAt W g K o H' := by rw [← (s.gist ok mem).2.1, e, (s'.gist ok mem).2.1]
/-- In rounds 5 to 8 of a resharing a new party lists one entry in an echo among the new parties. -/
theorem Sent.listing (s : Sent W g K o H) (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) (rs : o.t matches .reshare ..) (nd : ¬ Departs o.x.i o.t) (lo : 3 ≤ H.length)
    (hi : H.length < 7) : lastOf (runAt W g K o H).2 0 = some (storers o.t, true, false, msgAt W g K o H) ∧ echoOf (runAt W g K o H).2 = storers o.t ∧
      ((runAt W g K o H).2.phases 0).isSome ∧ ∀ a b, (msgAt W g K o H).entry a = (msgAt W g K o H).entry b := by
  have b := not_batch rs
  have s' := (sent_key b).1 s
  have wk : writeK o.t = 8 ∧ lockK o.t = 2 := by obtain ⟨t, _⟩ := o; cases t <;> first | exact ⟨rfl, rfl⟩ | cases rs
  simp only [msgAt, run_key b]
  rcases s'.cases b ok mem with ⟨-, -, a, m, k, -, -, -, -, -, al, -⟩ | ⟨-, a, c, m, k, -, -, -, p, -, -, w, hd, sent, al⟩
  · have := al.1.le; omega
  rcases al with ⟨-, sp, -⟩ | ⟨n, -⟩ | ⟨-, d, -⟩
  · obtain ⟨u₁, u₂⟩ := sp.1.last (by omega)
    have fl : m.spread = false := sp.1.spread.trans (decide_eq_false fun v => by have := v.2; omega)
    refine ⟨?_, by simp only [echoOf, p, hd, Option.elim_some, u₁], by rw [p]; rfl, tail_flat rs ok mem nd s' lo hi⟩
    simp only [lastOf, p, hd, Option.map_some, u₁, u₂, fl, sent]; rfl
  · omega
  · exact (nd d).elim
theorem Sent.stays (s : Sent W g K o H) (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) (lo : 5 ≤ H.length) : ¬ Departs o.x.i o.t :=
  fun d => by have := (s.old ok mem d).2.1; omega
namespace Both
variable {w : Both W} {j : Party G}
theorem kept_nil : w.Kept j o [] ↔ ∀ d, w.B.tail.lookup (o.x.rid, j, d) = none := by
  have no {d y} : ¬ (Trails o.t d ∧ ∃ H₀, H₀ <:+ gist o.t [] ∧ H₀.length + 1 = d ∧ y = w.msg o H₀) := fun ⟨u, H₀, a, b, _⟩ => by
    rw [List.eq_nil_of_suffix_nil a] at b; have := u.2; simp at b; omega
  exact ⟨fun h d => Option.eq_none_iff_forall_ne_some.2 fun y e => no ((h d y).1 e), fun h d y => iff_of_false (by rw [h d]; nofun) no⟩
theorem Kept.congr (h : w.Kept j o H) (e : gist o.t H' = gist o.t H) : w.Kept j o H' := by unfold Kept at h ⊢; rwa [e]
theorem Kept.cons {e} (h : w.Kept j o H) (n : ¬ Trails o.t (H.length + 2)) : w.Kept j o (e :: H) := fun d y => (h d y).trans (and_congr_right fun tr =>
  exists_congr fun H₀ => ⟨fun u => ⟨u.1.trans (List.suffix_cons ..), u.2⟩, fun u => ⟨(List.suffix_cons_iff.1 u.1).resolve_left fun c => n (by
    have := u.2.1; rw [c, List.length_cons, gist_length] at this; rwa [this]), u.2⟩⟩)
theorem Kept.push {e} (h : w.Kept j o H) (tr : Trails o.t (H.length + 2)) : w.B.tail.lookup (o.x.rid, j, H.length + 2) = none ∧
    ({ w with B := { w.B with tail := ((o.x.rid, j, H.length + 2), w.msg o (gist o.t (e :: H))) :: w.B.tail } } : Both W).Kept j o (e :: H) := by
  refine ⟨Option.eq_none_iff_forall_ne_some.2 fun y u => ?_, fun d y => ?_⟩
  · obtain ⟨-, H₀, a, b, -⟩ := (h _ y).1 u
    have := a.length_le; rw [gist_length] at this; omega
  by_cases c : d = H.length + 2
  · subst c
    refine (show _ ↔ _ = y by simp only [List.lookup_cons_self]; exact Option.some_inj).trans
      ⟨fun u => ⟨tr, _, List.suffix_refl _, by rw [gist_length]; rfl, u.symm⟩, fun ⟨_, H₀, a, b, u⟩ => ?_⟩
    rw [u, a.eq_of_length (by rw [gist_length, List.length_cons]; omega)]
  · dsimp only
    rw [List.lookup_cons, beq_false_of_ne fun u => c (Prod.mk.inj (Prod.mk.inj u).2).2]
    exact (h d y).trans (and_congr_right fun _ => exists_congr fun H₀ => ⟨fun u => ⟨u.1.trans (List.suffix_cons ..), u.2⟩,
      fun u => ⟨(List.suffix_cons_iff.1 u.1).resolve_left fun q => c (by have := u.2.1; rw [q, List.length_cons, gist_length] at this; omega), u.2⟩⟩)
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
