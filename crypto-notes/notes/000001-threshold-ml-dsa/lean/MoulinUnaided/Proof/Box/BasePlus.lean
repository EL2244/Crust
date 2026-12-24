import MoulinUnaided.Proof.Box.BaseNoise
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (O : Table) (D : Duo G) (n : Noises G)

namespace Duo
@[simp] theorem plus_runs : (D.plus O n).runs = D.1.s.runs := rfl
@[simp] theorem plus_tags : (D.plus O n).tags = D.1.s.tags := rfl
@[simp] theorem plus_recs : (D.plus O n).stored = D.1.s.stored := rfl
@[simp] theorem plus_reports : (D.plus O n).reports = D.1.s.reports := rfl
@[simp] theorem plus_made : (D.plus O n).made = D.1.s.made := rfl
@[simp] theorem plus_batches : (D.plus O n).batches = D.1.s.batches := rfl
@[simp] theorem plus_hands : (D.plus O n).reshares = D.1.s.reshares := rfl
@[simp] theorem plus_met : (D.plus O n).met = D.1.s.met := rfl
@[simp] theorem plus_coins : (D.plus O n).tosses = D.1.s.tosses := rfl
@[simp] theorem plus_fair : (D.plus O n).fair = D.1.s.fair := rfl
@[simp] theorem plus_tagged (P r L x) : (D.plus O n).Tagged P r L x ↔ D.1.s.Tagged P r L x := Iff.rfl
@[simp] theorem plus_leads (r j) : (D.plus O n).Leads r j ↔ D.1.s.Leads r j := Iff.rfl
@[simp] theorem plus_takes (P key) : (D.plus O n).Takes P key ↔ D.1.s.Takes P key := Iff.rfl
@[simp] theorem set_known (s : State G) (r u) : (D.set s).known O n r u = D.known O n r u := rfl
@[simp] theorem set_self : D.set D.1.s = D := rfl
@[simp] theorem set_holder (s : State G) (of) : (D.set s).holder of = D.holder of := rfl
@[simp] theorem set_found (s : State G) : (D.set s).Found ↔ D.Found := Iff.rfl
def onMember (r : ℕ) (j : Party G) (b : PartyRun G) : PartyRun G := match D.1.s.runs[r]? with
  | some u => if lead u.parties = some j then (D.known O n r u).member (nth n r) u b else b
  | none => b
def onWave (a : Request G) : Request G := match D.1.s.runs[a.run]? with
  | some u => if lead u.parties = some a.party then (D.known O n a.run u).wave (nth n a.run) a else a
  | none => a
theorem plus_member (r j) : (D.plus O n).place r j = D.onMember O n r j (D.1.s.place r j) := rfl
theorem plus_waves : (D.plus O n).requests = D.1.s.requests.map (D.onWave O n) := rfl
variable {D} {r : ℕ} {j : Party G} {u : Run G} {a : Request G}
theorem plus_held (hu : D.1.s.runs[r]? = some u) (j) :
    (D.plus O n).held r j = D.1.s.held r j + (D.known O n r u).held (nth n r) u j := by simp only [plus, hu, Option.elim]
theorem plus_held_none (hu : D.1.s.runs[r]? = none) (j) : (D.plus O n).held r j = D.1.s.held r j := by
  simp only [plus, hu, Option.elim, add_zero]
theorem onMember_lead (hu : D.1.s.runs[r]? = some u) (hl : lead u.parties = some j) (b) :
    D.onMember O n r j b = (D.known O n r u).member (nth n r) u b := by simp only [onMember, hu, hl, if_true]
theorem onMember_other (h : ¬ D.1.s.Leads r j) (b) : D.onMember O n r j b = b := by
  unfold onMember; split
  · next u hu => exact if_neg fun e => h ⟨u, hu, e⟩
  · rfl
theorem onWave_lead (hu : D.1.s.runs[a.run]? = some u) (hl : lead u.parties = some a.party) :
    D.onWave O n a = (D.known O n a.run u).wave (nth n a.run) a := by simp only [onWave, hu, hl, if_true]
theorem onWave_other (h : ¬ D.1.s.Leads a.run a.party) : D.onWave O n a = a := by
  unfold onWave; split
  · next u hu => exact if_neg fun e => h ⟨u, hu, e⟩
  · rfl
theorem onWave_field {β : Type} (f : Request G → β) (h : ∀ (K : Known) v, f (K.wave v a) = f a) : f (D.onWave O n a) = f a := by
  unfold onWave; split
  · split_ifs
    · exact h ..
    · rfl
  · rfl
variable (D) (r j a)
@[simp] theorem onMember_seen (b) : (D.onMember O n r j b).seen = b.seen := by
  unfold onMember; split
  · split_ifs <;> rfl
  · rfl
@[simp] theorem plus_seen : ((D.plus O n).place r j).seen = (D.1.s.place r j).seen := onMember_seen ..
@[simp] theorem onWave_seat : (D.onWave O n a).party = a.party := onWave_field O n _ fun _ _ => rfl
@[simp] theorem onWave_run : (D.onWave O n a).run = a.run := onWave_field O n _ fun _ _ => rfl
@[simp] theorem onWave_start : (D.onWave O n a).start = a.start := onWave_field O n _ fun _ _ => rfl
@[simp] theorem onWave_seen : (D.onWave O n a).seen = a.seen := onWave_field O n _ fun _ _ => rfl
@[simp] theorem onWave_mu : (D.onWave O n a).mu = a.mu := onWave_field O n _ fun _ _ => rfl
theorem plus_wave_at (c : ℕ) : (D.plus O n).requests[c]? = D.1.s.requests[c]?.map (D.onWave O n) := List.getElem?_map ..
@[simp] theorem plus_look : (D.plus O n).look = D.1.s.look := by
  simp only [State.look, plus_seen, plus_waves, List.map_map, plus_tags, comp_def, onWave_seat, onWave_run, onWave_seen]

theorem plus_put (b : PartyRun G) :
    (D.set (D.1.s.put r j b)).plus O n = (D.plus O n).put r j (D.onMember O n r j b) := by
  have e : ((D.set (D.1.s.put r j b)).plus O n).place = ((D.plus O n).put r j (D.onMember O n r j b)).place := by
    funext r' j'
    rw [plus_member]
    show D.onMember O n r' j' _ = _
    simp only [State.put]
    by_cases hr : r' = r
    · subst hr
      by_cases hj : j' = j
      · subst hj; simp only [update_self]
      · simp only [update_self, update_of_ne hj]; rfl
    · simp only [update_of_ne hr]; rfl
  exact congrArg (fun m => { D.plus O n with place := m }) e
theorem plus_echo (b : PartyRun G) (x : Option Moulin.F) :
    (D.set (D.1.s.echo r j b x)).plus O n = (D.plus O n).echo r j (D.onMember O n r j b) x := by
  unfold State.echo
  rw [← plus_put, onMember_seen]; rfl
theorem plus_wave (c : ℕ) (b : Request G) : (D.set (D.1.s.request c b)).plus O n = (D.plus O n).request c (D.onWave O n b) :=
  congrArg (fun w => { D.plus O n with requests := w }) List.map_set
end Duo
variable {r : ℕ} {j : Party G} {u : Run G}
@[simp] theorem State.put_member (s : State G) (b : PartyRun G) : (s.put r j b).place r j = b := by
  simp only [State.put, update_self]
@[simp] theorem State.put_put (s : State G) (a b : PartyRun G) : (s.put r j a).put r j b = s.put r j b := by
  simp only [State.put, update_self, update_idem]
@[simp] theorem State.put_echo (s : State G) (a b : PartyRun G) (x) : (s.put r j a).echo r j b x = s.echo r j b x := by
  simp only [State.echo, State.put, update_self, update_idem]

theorem Duo.known_congr {n n' : Noises G} (r : ℕ) (h : (nth n' u.of).tk = (nth n u.of).tk) :
    D.known O n' r u = D.known O n r u := by simp only [Duo.known, h]
theorem Duo.known_set {v : Noise} (h : v.tk = (nth n r).tk) (r' u) : D.known O (n.set r v) r' u = D.known O n r' u :=
  D.known_congr O r' (n.nth_set_field v Noise.tk h _)
variable (K : Known) {v v' : Noise}
theorem Known.wave_congr (h : v'.try = v.try) (a : Request G) : K.wave v' a = K.wave v a := by
  obtain ⟨_, _, _, _, _, _, _⟩ := v; obtain ⟨_, _, _, _, _, _, _⟩ := v'; cases h; rfl
theorem Known.held_congr (h : v'.ψ = v.ψ) (h' : v'.ψq = v.ψq) (u : Run G) (j) : K.held v' u j = K.held v u j := by
  obtain ⟨_, _, _, _⟩ := v; obtain ⟨_, _, _, _⟩ := v'; cases h; cases h'; rfl
theorem Duo.plus_congr {n n' : Noises G} (hm : ∀ r j, D.onMember O n' r j (D.1.s.place r j) = D.onMember O n r j (D.1.s.place r j))
    (hw : ∀ a ∈ D.1.s.requests, D.onWave O n' a = D.onWave O n a)
    (hh : ∀ r u, D.1.s.runs[r]? = some u → ∀ j, (D.known O n' r u).held (nth n' r) u j = (D.known O n r u).held (nth n r) u j) :
    D.plus O n' = D.plus O n := by
  have e1 : (D.plus O n').place = (D.plus O n).place := funext₂ hm
  have e2 : (D.plus O n').requests = (D.plus O n).requests := List.map_congr_left hw
  have e3 : (D.plus O n').held = (D.plus O n).held := funext₂ fun r j => by
    cases hu : D.1.s.runs[r]? with
    | none => rw [Duo.plus_held_none O _ hu, Duo.plus_held_none O _ hu]
    | some u => rw [Duo.plus_held O _ hu, Duo.plus_held O _ hu, hh r u hu]
  have e (x : Noises G) : D.plus O x =
      { D.1.s with place := (D.plus O x).place, requests := (D.plus O x).requests, held := (D.plus O x).held } := rfl
  rw [e n', e1, e2, e3, ← e n]
theorem Duo.plus_set (htk : v.tk = (nth n r).tk)
    (hm : ∀ u j, D.1.s.runs[r]? = some u → lead u.parties = some j →
      (D.known O n r u).member v u (D.1.s.place r j) = (D.known O n r u).member (nth n r) u (D.1.s.place r j))
    (hw : ∀ u, ∀ a ∈ D.1.s.requests, a.run = r → D.1.s.runs[r]? = some u → lead u.parties = some a.party →
      (D.known O n r u).wave v a = (D.known O n r u).wave (nth n r) a)
    (hh : ∀ u j, D.1.s.runs[r]? = some u → (D.known O n r u).held v u j = (D.known O n r u).held (nth n r) u j) :
    D.plus O (n.set r v) = D.plus O n := by
  have at' {β : Type} (r' : ℕ) (f : Noise → β) (h : r' = r → f v = f (nth n r)) : f (nth (n.set r v) r') = f (nth n r') := by
    by_cases e : r' = r
    · exact n.nth_set_field v f (h e) r'
    · rw [n.nth_set_ne v e]
  refine D.plus_congr O (fun r' j => ?_) (fun a ha => ?_) fun r' u hu j => ?_
  · by_cases hl : D.1.s.Leads r' j
    · obtain ⟨u, hu, hl⟩ := hl
      rw [Duo.onMember_lead O _ hu hl, Duo.onMember_lead O _ hu hl, D.known_set O n htk]
      exact at' r' (fun x => (D.known O n r' u).member x u _) fun e => by subst e; exact hm u j hu hl
    · rw [Duo.onMember_other O _ hl, Duo.onMember_other O _ hl]
  · by_cases hl : D.1.s.Leads a.run a.party
    · obtain ⟨u, hu, hl⟩ := hl
      rw [Duo.onWave_lead O _ hu hl, Duo.onWave_lead O _ hu hl, D.known_set O n htk]
      exact at' a.run (fun x => (D.known O n a.run u).wave x a) fun e => by subst e; exact hw u a ha rfl hu hl
    · rw [Duo.onWave_other O _ hl, Duo.onWave_other O _ hl]
  · rw [D.known_set O n htk]
    exact at' r' (fun x => (D.known O n r' u).held x u j) fun e => by subst e; exact hh u j hu

theorem Duo.valid_eq (hu : D.1.s.runs[r]? = some u) : D.Valid r = Box.Valid u.row (D.holder u.of).s (D.1.told r) :=
  funext fun d => by simp [Duo.Valid, hu]
theorem Duo.holds_iff (hu : D.1.s.runs[r]? = some u) (L) :
    (D.1.told r).Holds (D.Valid r) u L ↔ (D.known O n r u).Holds u L := by rw [D.valid_eq hu]; rfl

variable {O D}
theorem Duo.Facts.run_lt (f : D.Facts O) (hu : D.1.s.runs[r]? = some u) : r < G.runs := by
  have := f.counts; have := (List.getElem?_eq_some_iff.1 hu).1
  unfold Setup.runs; omega
theorem Duo.Facts.of_lt (f : D.Facts O) (hu : D.1.s.runs[r]? = some u) : u.of < G.runs := by
  have := f.counts; have := (f.runs r u hu).lt
  unfold Setup.runs; omega
theorem Duo.holder_at {of : ℕ} (h : of < D.2.length) : D.2[of]? = some (D.holder of) := by
  simp [Duo.holder, h]

theorem couples_same {x : Call G} (h : ∀ n, fixed O (answer x (D.plus O n)) =
    (fixed O (both x D)).map fun r => (r.1, r.2.plus O n)) : Couples O D x :=
  fun F _ => le_add_right <| le_of_eq <| by simp only [h, mean_map]; exact mean_comm ..
theorem couples_play {x : Call G} (h : Sim.judged D.Valid x D.1 = D.1.play x) (e : ∀ n, fixed O (answer x (D.plus O n)) =
    (fixed O (answer x D.1.s)).map fun o => (o.1, (D.set o.2).plus O n)) : Couples O D x :=
  couples_same fun n => by rw [e, both_play O h, PMF.map_comp]; rfl
theorem couplesPlain : CouplesPlain := fun G O D _ _ => by
  refine ⟨fun z => couples_play rfl fun n => ?_, fun ρ v => couples_play rfl fun n => ?_, couples_play rfl fun n => ?_⟩
  · simp only [answer, fixed_map, fixed_call, PMF.pure_map]
  · simp only [answer, State.toss]
    by_cases h : D.1.s.tosses.length < G.coins
    · rw [if_pos h, if_pos (show (D.plus O n).tosses.length < _ from h), fixed_map, fixed_map, fixed_sample, PMF.map_comp]; rfl
    · rw [if_neg h, if_neg (show ¬ (D.plus O n).tosses.length < _ from h)]
      exact (PMF.pure_map (fun o => (o.1, (D.set o.2).plus O n)) (none, D.1.s)).symm
  · simp only [answer, fixed_pure, PMF.pure_map, Duo.plus_look]
end MoulinUnaided.Box
