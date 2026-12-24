import MoulinHelped.Fallback.Proof.TrueWalk
import MoulinHelped.Proof.Correct.Top
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Link
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {t : Task G} {i : Party G}

theorem at_ans (x : Ask) : x.at g = x.ans g := by
  have pure_inj {γ : Type} {a b : γ} (h : (PMF.pure a : PMF γ) = PMF.pure b) : a = b :=
    (PMF.mem_support_pure_iff ..).1 (h ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  refine pure_inj ((fixed_eval g (noDraw_code x)).symm.trans ?_)
  cases x with
  | offsets r A mu wt =>
    have e : fixed g (each 32 fun τ : Fin 32 => (wt τ).elim (pure none) (pickOffset r hash A mu)) =
        PMF.pure fun τ : Fin 32 => (wt τ).bind (Up.Table.pick g r A mu) :=
      Up.fixed_each_pure g fun τ => by
        cases wt τ with
        | none => rfl
        | some x => exact Up.fixed_steer g _ A _ x
    rw [Ask.code, fixed_map, e, PMF.pure_map]
    exact congrArg _ (funext fun τ => by simp only [Ask.ans, dite_eq_ite])
  | _ => rfl
theorem fit_same {s : Finset (Party G)} {f} {l l' : Party G → Vals} (h : ∀ j ∈ s, l j = l' j) : fit G.point s f l = fit G.point s f l' := by
  have : (fun c => ∀ j ∈ s, l j = curve f c (G.point j)) = fun c => ∀ j ∈ s, l' j = curve f c (G.point j) :=
    funext fun c => propext (forall₂_congr fun j m => by rw [h j m])
  let F (p : (ℕ → Vals) → Prop) : Option (ℕ → Vals) := if h : ∃ c, p c then some h.choose else none
  exact congrArg F this

variable {l : List (RoundSeen G)} {b : Option β} {full : Bool} {due : Option Vals} (hi : i ∈ t.parties)
include hi
theorem path_list {x st} {K : (ℕ → Vals) → PostCommit G β}
    (h : Path g t i (.send (listFlight t i x st) fun _ l => (fit G.point t.parties t.f l).elim .fail K) l b full due) :
    ∃ sn l' f, l = sn :: l' ∧ fit G.point t.parties t.f (fun j => (sn.messages j).entry j) = some f ∧ sn.fitted = some f ∧
      (∀ j ∈ t.parties, ∀ d ∈ due, (sn.messages j).entry j = codeword t.f d (G.point j)) ∧ Path g t i (K f) l' b full none := by
  have ne : t.parties ≠ ∅ := Nonempty.ne_empty ⟨i, hi⟩
  rcases l with _ | ⟨sn, l⟩
  · exact h.elim
  obtain ⟨ow, f, h1, h2⟩ := h
  rw [if_neg (by exact ne)] at h2
  obtain ⟨⟨a, hv⟩, h2, h3⟩ := h2
  have sh (j) : shownAt (listFlight t i x st) sn.messages j = (sn.messages j).entry j := by simp [shownAt, listFlight, ne]
  have e : fit G.point t.parties t.f (fun j => (sn.messages j).entry j) = some f := by
    rw [tested, if_pos (.inl (by simp [listFlight, hi]))] at h1
    exact (fit_same fun j _ => (sh j).symm).trans h1
  refine ⟨sn, l, f, rfl, e, by simpa [listFlight, hi] using h2, fun j hj d hd => sh j ▸ ow j hj d hd, ?_⟩
  have : fit G.point t.parties t.f (hubEntries (listFlight t i x st) sn.view i) = some f :=
    (fit_same fun j hj => by simp [hubEntries, listFlight, hv, formReply, hj]).trans e
  simp only [this, Option.elim] at h3
  exact h3
theorem path_spread (hG : G.Ok) (ok : t.Ok) (hn : t.receivers = ∅) {n x st} {K : Vals × Vals → PostCommit G β} (h : Path g t i (openBatched t i n x 0 st >>= K) l b full due) :
    ∃ s₁ s₂ l' f y, l = s₁ :: s₂ :: l' ∧ fit G.point t.parties t.f (fun j => (s₁.messages j).toCoordinator) = some f ∧ s₁.fitted = some f ∧
      Path g t i (K (cut n (f 0), y)) l' b full none := by
  have ne : t.parties ≠ ∅ := Nonempty.ne_empty ⟨i, hi⟩
  rw [spread_bind] at h
  rcases l with _ | ⟨sn, l⟩
  · exact h.elim
  obtain ⟨-, f, h1, h2⟩ := h
  rw [if_neg (by exact ne)] at h2
  obtain ⟨⟨a, hv⟩, h2, h3⟩ := h2
  have e : fit G.point t.parties t.f (fun j => (sn.messages j).toCoordinator) = some f := h1
  obtain ⟨c, hc⟩ : ∃ c, fit G.point t.parties t.f (hubEntries (spreadFlight t n x st) sn.view i) = some c :=
    fit_of_curve (c := fun m => codeword t.f (f m) (G.point i)) fun j hj => by
      rw [hv]; exact (congrArg (codeword t.f · _) (fit_spec e j hj)).trans (map_curve (symbolsL _ _) ..)
  simp only [hc, Option.elim] at h3
  obtain ⟨s₂, l', c', rfl, h4, -, ow, h5⟩ := path_list hi h3
  have many : t.f + 1 ≤ #t.parties := by have := (f_bounds hG ok hn).2; omega
  have u := fit_unique ((point_injOn hG _).mono (coe_subset.2 ok.1)) (fun a _ => (point_le hG a).2) many h4
    (c' := fun k g => f 0 ((t.f + 1) * g + k)) fun j hj => ow j hj _ rfl
  rw [show (fun e => c' (e % (t.f + 1)) (e / (t.f + 1))) = f 0 from funext fun e => by
    rw [u _ (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))]; exact congrArg (f 0) (Nat.div_add_mod _ _)] at h5
  exact ⟨sn, s₂, l', f, _, rfl, e, h2, h5⟩
def images (t : Task G) (A : Mat) (word : Vals) (told : ℕ → Option (ℕ → Moulin.Fp)) (τ : ℕ) : Option (Vec 6 Fq) :=
  (told τ).map fun x => fun k => (word (1536 * τ + k)).2 + Common.image A (rounded t x 0) k
theorem path_load (hG : G.Ok) (ok : t.Ok) (hn : t.receivers = ∅) {key word told p} (h : Path g t i (openMaskedKey t i key word told) l (some p) full due) :
    l.length = 3 ∧ full = false ∧ p.key = key ∧ p.A = g (.a key.rho) ∧ p.image = images t p.A word told := by
  obtain ⟨s₁, s₂, l', f, c, rfl, -, -, e, h1, h2⟩ := path_spread hi hG ok hn h
  cases e
  exact ⟨by simp [h1], h2, rfl, rfl, rfl⟩
def liveOn (g : Oracles) (t : Task G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) (w : Vals) : List ℕ :=
  ts.filter fun τ => ((Ask.offsets t.row p.A (Up.Table.mu g (p.key.pk p.A) m) (tildes p ts w)).ans g τ).map (·.c) ≠ none
theorem path_sign (hG : G.Ok) (ok : t.Ok) (hn : t.receivers = ∅) {p ts m} {b : Option Unit} (h : Path g t i (signing t i p ts m) l b full due) : ∃ s₀ s₁ s₂ l' f₁, l = s₀ :: s₁ :: s₂ :: l' ∧
    fit G.point t.parties t.f (fun j => (s₁.messages j).toCoordinator) = some f₁ ∧ s₁.fitted = some f₁ ∧
    let live := liveOn g t p ts m (cut (0, 1536 * ts.length) (f₁ 0))
    (live = [] ∧ full = false ∧ l'.length = 1) ∨ ∃ s₃ s₄ l'' f₄, l' = s₃ :: s₄ :: l'' ∧
      fit G.point t.parties t.f (fun j => (s₄.messages j).entry j) = some f₄ ∧ s₄.fitted = some f₄ ∧
      (((live.filter fun τ => (f₄ 0 (live.idxOf τ)).1 = 1) = [] ∧ full = false ∧ l''.length = 1) ∨
        ∃ s₅ f₅, l'' = [s₅] ∧ full = true ∧ fit G.point t.parties t.f (fun j => (s₅.messages j).toCoordinator) = some f₅ ∧ s₅.fitted = some f₅) := by
  have ne : t.parties ≠ ∅ := Nonempty.ne_empty ⟨i, hi⟩
  rw [signing_eq, Path, at_ans] at h
  rcases l with _ | ⟨s₀, l⟩
  · exact h.elim
  obtain ⟨-, f, -, h⟩ := h
  rw [if_neg (by exact ne)] at h
  obtain ⟨s₁, s₂, l', f₁, c₂, rfl, h1, h2, h⟩ := path_spread hi hG ok hn h.2.2
  refine ⟨s₀, s₁, s₂, l', f₁, rfl, h1, h2, ?_⟩
  intro live
  change Path g t i (require (_ ≠ []) >>= fun _ => _) _ _ _ _ at h
  rw [at_ans] at h
  change Path g t i (require (live ≠ []) >>= fun _ => openChecked t i _ _ >>= signAcc t i _ live) _ _ _ _ at h
  by_cases e : live = []
  · rw [require, if_neg (not_not.2 e)] at h
    exact .inl ⟨e, h.2.2, h.2.1⟩
  rw [require, if_pos e] at h
  change Path g t i (openChecked t i _ _ >>= signAcc t i _ live) _ _ _ _ at h
  rw [opened_bind] at h
  obtain ⟨s₃, l₃, f₃, rfl, -, -, -, h⟩ := path_list hi h
  rw [signAcc, opened_bind] at h
  obtain ⟨s₄, l₄, f₄, rfl, h4, h5, -, h⟩ := path_list hi h
  refine .inr ⟨s₃, s₄, l₄, f₄, rfl, h4, h5, ?_⟩
  change Path g t i (require ((live.filter fun τ => (f₄ 0 (live.idxOf τ)).1 = 1) ≠ []) >>= fun _ => .send _ _) _ _ _ _ at h
  by_cases e : (live.filter fun τ => (f₄ 0 (live.idxOf τ)).1 = 1) = []
  · rw [require, if_neg (not_not.2 e)] at h
    exact .inl ⟨e, h.2.2, h.2.1⟩
  rw [require, if_pos e] at h
  rcases l₄ with _ | ⟨s₅, l₅⟩
  · exact h.elim
  obtain ⟨-, f₅, h6, h⟩ := h
  rw [if_pos rfl] at h
  obtain ⟨rfl, -, h7, h8⟩ := h
  exact .inr ⟨s₅, f₅, rfl, h7, by rw [tested, if_pos (.inr rfl)] at h6; exact (fit_same fun j _ => (if_pos (.inr rfl)).symm).trans h6, h8⟩
end MoulinHelped.Fallback.Link
