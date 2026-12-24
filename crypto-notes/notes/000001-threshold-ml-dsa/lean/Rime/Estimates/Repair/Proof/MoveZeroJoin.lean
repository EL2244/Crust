import Rime.Estimates.Repair.Proof.KeyGeneration.EndTwin
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellEufPlan
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvStep
import Rime.Estimates.Repair.Proof.MoveZeroLink
open Common.Hop Rime.Estimates.Repair.Moves.Lidded
noncomputable section
namespace Rime.Estimates.Repair.Moves.Zeroed
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks asks_bind asks_via leaves_mono leaves_fmap)
open Rime.Estimates.Repair.Moves.Lidded (Fix Wd Tb hostL KL mix sdOf Calm val_bind val_pure val_map leaves_fixed leaves_via val_bl avg_slack seen kept route_open kept_open open_check Open)
open Rime.Estimates.Repair.Still.Keygen (priv answer₁)
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type} [M : Caps]

theorem Tied.move {s s' : Over G} {t t' : Still.State T} {U U' X X' : Tb G} (h : Tied s t U U') (c : Calm padded U U' X X')
    (lk : Link s' t') (l : ∃ l, t'.signers = t.signers ++ l) (se : s'.sent = s.sent) : Tied s' t' X X' := by
  obtain ⟨l, e⟩ := l
  have sd : ∀ o ∈ s.sent, sdOf t' o.n = sdOf t o.n := fun o ho => by
    obtain ⟨a, ha, -⟩ := (h.1.sent o ho).2.1
    unfold sdOf; rw [e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1]
  have mk : ∀ o ∈ s.sent, maskOf t' o = maskOf t o := fun o ho => by unfold maskOf; rw [sd o ho]
  obtain ⟨off, no, so⟩ := h.2
  refine ⟨lk, c.1, fun m hm => ?_, fun o ho => ?_⟩
  · rw [se] at hm; rw [(c.2 _ rfl).1, (c.2 _ rfl).2]; exact no m hm
  · rw [se] at ho
    obtain ⟨y, h1, h2, h3⟩ := so o ho
    exact ⟨y, by rw [(c.2 _ rfl).2]; exact h1, by rw [(c.2 _ rfl).1, mk o ho]; exact h2, by rw [mk o ho]; exact h3⟩
omit M in
theorem get_append {l l' : List β} {n : ℕ} {a : β} (h : l[n]? = some a) : (l ++ l')[n]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
theorem Link.extend {s : Over G} {t : Still.State T} (h : Link s t) (a : Group G × Held G) :
    Link { s with count := s.count + 1 } { t with signers := t.signers ++ [a] } :=
  ⟨h.params, h.vk, h.away, by simp [h.count], fun e he => let ⟨b, hb, c⟩ := h.signers e he; ⟨b, get_append hb, c⟩,
    fun o ho => let ⟨q, ⟨b, hb, c⟩, g⟩ := h.sent o ho; ⟨q, ⟨b, get_append hb, c⟩, g⟩, h.nodup, h.small.of ⟨rfl, rfl⟩⟩
theorem Link.join {s : Over G} {t : Still.State T} (h : Link s t) (a : Group G × Held G) (hm : Home G) :
    Link (s.join true hm a.1.gid a.2.i) { t with signers := t.signers ++ [a] } := by
  refine ⟨h.params, h.vk, h.away, by simp [Over.join, h.count], fun e he => ?_, fun o ho => ?_, h.nodup,
    h.small.of (gifted_join s true hm a.1.gid a.2.i)⟩
  · simp only [Over.join, if_true, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨b, hb, c⟩ := h.signers e he; exact ⟨b, get_append hb, c⟩
    · exact ⟨a, by rw [← h.count, List.getElem?_concat_length], rfl, rfl⟩
  · obtain ⟨q, ⟨b, hb, c⟩, g⟩ := h.sent o ho; exact ⟨q, ⟨b, get_append hb, c⟩, g⟩

omit M in
theorem follow_open (g : Lidded.Fix T) (h : Home G) {p : X T α} (o : Open p) (t : Still.State T) :
    Follow (hostL g) (fun a t' => t' = t ∧ a = Hop.eval (seen g) p) (p.via (route h)) t := by
  induction p with
  | ret a => exact ⟨rfl, rfl⟩
  | draw p k ih => exact o.elim
  | ask z k ih =>
    refine follow_bind (I' := fun v t' => t' = t ∧ v = seen g z) ?_ fun v t' ⟨e, ev⟩ => ?_
    · rw [route_open h o.1]
      intro r hr
      have : hostL g (.ora z) t = .pure (seen g z, t) := rfl
      rw [this] at hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, rfl⟩
    · subst e ev; exact ih _ (o.2 _)

def Grew (t t' : Still.State T) (l : List (Group G × Held G)) : Prop :=
  t'.signers = t.signers ++ l ∧ t'.description = t.description ∧ t'.vk = t.vk ∧ t'.away = t.away
omit M in
theorem recover_support (g : Lidded.Fix T) (i : Party G) (r : RecoveryData G) (t : Still.State T) {p : Description G} (hp : t.description = some p)
    (hi : Honest i) {c : Group G} (hc : Hop.eval (seen g) (check p r).run = some c) :
    ∀ y ∈ (hostL g (.recover i r) t).support, ∃ l, Grew t y.2 l ∧
      ((y.1.1 = true ∧ ∃ a, l = [a] ∧ a.1.gid = c.gid ∧ a.2.i = i) ∨ (y.1.1 = false ∧ l = [])) := by
  intro y hy
  rw [hostL, openHost_other (x := .recover i r) nofun] at hy
  change y ∈ (fixed g ((Still.answer (.recover i r) t).via (priv i))).support at hy
  rw [Still.Keygen.fixed_via g (fun z => by unfold priv; split <;> exact noDraw_call _)] at hy
  simp only [Still.answer, hp, hi, if_true] at hy
  rw [fixed_bind, fixed_eval _ (Still.Keygen.Shell.plain_noDraw (Still.Keygen.Shell.pl_recover p _ i r)), PMF.pure_bind,
    fixed_map] at hy
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  generalize ho : Hop.eval (fun z => Hop.eval g (priv i z)) (recover p (t.seed i) i r).run = o
  rcases o with _ | ⟨c', a⟩
  · exact ⟨[], ⟨by simp, hp.symm, rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩
  · refine ⟨[(c', a)], ⟨rfl, hp.symm, rfl, rfl⟩, .inl ⟨rfl, (c', a), rfl, ?_, ?_⟩⟩
    all_goals
      rw [Still.Keygen.Shell.eval_recover] at ho
      split_ifs at ho
      obtain ⟨y, -, hy⟩ := Option.bind_eq_some_iff.1 ho
      obtain ⟨a', ha, e⟩ := Option.map_eq_some_iff.1 hy
      cases e
    · rw [Still.Keygen.Shell.eval_check] at hc
      split_ifs at hc
      cases hc; rfl
    · exact (Lidded.load_some _ ha).1
theorem Link.near {s : Over G} {t : Still.State T} (h : Link s t) (gid : Dig) (P : Public G) :
    Link { s with near := (gid, P) :: s.near } t := ⟨h.params, h.vk, h.away, h.count, h.signers, h.sent, h.nodup, h.small.of ⟨rfl, rfl⟩⟩
theorem Link.lose {s : Over G} {t : Still.State T} (h : Link s t) : Link { s with lost := true } t :=
  ⟨h.params, h.vk, h.away, h.count, h.signers, h.sent, h.nodup, h.small.of ⟨rfl, rfl⟩⟩
theorem Link.grew {s : Over G} {t t' : Still.State T} (h : Link s t) (e : Grew t t' []) : Link s t' := by
  obtain ⟨e1, e2, e3, e4⟩ := e
  rw [List.append_nil] at e1
  exact ⟨e2.trans h.params, e3.trans h.vk, by rw [e4]; exact h.away, by rw [e1]; exact h.count, by rw [e1]; exact h.signers,
    by rw [e1]; exact h.sent, h.nodup, h.small⟩
theorem Link.grewJoin {s : Over G} {t t' : Still.State T} {a : Group G × Held G} (h : Link s t) (e : Grew t t' [a]) (hm : Home G) :
    Link (s.join true hm a.1.gid a.2.i) t' := by
  obtain ⟨e1, e2, e3, e4⟩ := e
  have := h.join a hm
  exact ⟨e2.trans this.params, e3.trans this.vk, by rw [e4]; exact this.away, by rw [e1]; exact this.count,
    by rw [e1]; exact this.signers, by rw [e1]; exact this.sent, this.nodup, this.small⟩
omit M in
theorem follow_check (g : Lidded.Fix T) (s : Over G) (r : RecoveryData G) (t : Still.State T) :
    Follow (hostL g) (fun o t' => t' = t ∧ ∀ c, o = some c → ∃ p, s.params = some p ∧ Hop.eval (seen g) (check p r).run = some c)
      (s.params.elim (pure none) fun p => text (.inr 0) (check p r)) t := by
  rcases hp : s.params with _ | p
  · exact ⟨rfl, fun _ h => by cases h⟩
  · exact follow_mono (follow_open g _ (open_check p r) t) fun o t' ⟨e, eo⟩ => ⟨e, fun c h => ⟨p, rfl, eo ▸ h⟩⟩
theorem follow_recover (g : Lidded.Fix T) (i : Party G) (r : RecoveryData G) (s : Over G) (t : Still.State T) (hl : Link s t) :
    Follow (hostL g) (fun a t' => Link a.2 t' ∧ a.2.sent = s.sent ∧ ∃ l, t'.signers = t.signers ++ l) (act 5 (.recover i r) s) t := by
  have stay : Link s t ∧ s.sent = s.sent ∧ ∃ l, t.signers = t.signers ++ l := ⟨hl, rfl, [], by simp⟩
  unfold act; dsimp only
  split_ifs with hi
  swap; · exact stay
  unfold checked
  refine follow_bind (follow_check g s r t) fun o t' ⟨e, eo⟩ => ?_
  subst t'
  rcases o with _ | c
  · exact stay
  obtain ⟨p, hp, hc⟩ := eo c rfl
  dsimp only
  split_ifs
  · exact ⟨hl.lose, by first | rfl | trivial, [], by simp⟩
  refine follow_map ?_
  show ∀ y ∈ (hostL g (.recover i r) t).support, _
  intro y hy
  obtain ⟨l, ey, hc'⟩ := recover_support g i r t (hl.params.trans hp) hi hc y hy
  show _ ∧ _ ∧ _
  rcases hc' with ⟨h1, a, rfl, h2, h3⟩ | ⟨h1, rfl⟩
  · rw [h1, ← h2, ← h3]; exact ⟨(hl.near _ _).grewJoin ey (.inl a.2.i), by first | rfl | trivial, [a], ey.1⟩
  · rw [h1]; simp only [Over.join, Bool.false_eq_true, if_false]; exact ⟨(hl.near _ _).grew ey, by first | rfl | trivial, [], ey.1⟩
theorem step_recover (i : Party G) (r : RecoveryData G) : Step (T := T) (.recover i r) := fun g s t U U' F F' n h => by
  rw [act_alike alike45 (.recover i r) nofun nofun s]
  refine follow_le (asks_act (.recover i r) nofun nofun s) (follow_recover g i r s t h.1) h.2.off
    fun a t' X X' ⟨lk, se, l⟩ c => ?_
  exact (n.tied a.1 a.2 t' X X' (h.move c lk l se)).trans (by rw [rest, rest, se])
end Rime.Estimates.Repair.Moves.Zeroed
