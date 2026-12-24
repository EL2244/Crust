import Common.OracleGames.Proof.AlikeLaw
import Rime.Estimates.Repair.Proof.Identity.Base
import Rime.Estimates.Repair.Proof.Identity.Form
import Rime.Estimates.Repair.Proof.Identity.MakeLaw
import Rime.Proof.Identity.Base
import Rime.Proof.Identity.Carry
open Common.Hop Rime.Identity
noncomputable section
namespace Rime.Estimates.Repair.Still.Identity.Make
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shell
open Rime.Identity (alike_again alike_of_eq asks_map asks_mono asks_route hedged via_self)
open Rime.Identity.Make (pot)
set_option linter.unusedSectionVars false
variable [Spares]
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type}

def mk (m : ℕ) : Reading T (V₂ T)
  | .inr (.seed i (.run V _)) => call (Sum.inr (m, i, V))
  | z => call (Sum.inl z)
def att : Reading T (V₂ T) := fun z => call (Sum.inl z)
def spare (m : ℕ) : Route T := fun z => (mk m z).via w0
theorem att_w0 (z : Ora T ⊕ Cell G) : (att z).via w0 = call z := Rime.Keygen.via_call _ _
theorem mk_w1 (m : ℕ) (z : Ora T ⊕ Cell G) : (mk m z).via w1 = named m z := by
  rcases z with z | c
  · exact Rime.Keygen.via_call _ _
  · cases c with
    | seed i x => cases x <;> exact Rime.Keygen.via_call _ _
    | _ => exact Rime.Keygen.via_call _ _
theorem free_of_quiet {z : Ora T ⊕ Cell G} (h : Quiet z) : Free z := by
  rcases z with z | c
  · trivial
  · cases c <;> (try (rename_i x; cases x)) <;> first | exact h.elim | trivial
theorem mk_free (m : ℕ) {z : Ora T ⊕ Cell G} (h : Free z) : mk m z = att z := by
  rcases z with z | c
  · rfl
  · cases c with
    | seed i x => cases x <;> first | exact h.elim | rfl
    | sigma _ => exact h.elim
    | _ => rfl
theorem spare_free (m : ℕ) {z : Ora T ⊕ Cell G} (h : Free z) : spare m z = call z := by
  rw [spare, mk_free m h]; exact att_w0 z
theorem free_priv (i : Party G) (s : Dig) (z : Ora T) (h : Near' s z) : Rime.Keygen.Asks Free (priv i z) := by
  rcases z with x | _ | _ | _ <;> (try cases x) <;> first | exact h.elim | exact ⟨trivial, fun _ => trivial⟩
theorem free_via {p : Y T α} {s : Dig} (h : On (Near' s) p) (i : Party G) : Rime.Keygen.Asks Free (p.run.via (priv i)) :=
  asks_route (free_priv i s) h

theorem free_stepped (p : Description G) (m : ℕ) (i : Party G) (a : Run G) (r : Reply G) (t : St T) :
    Rime.Keygen.Asks Free (stepped p m i a r t) := by
  refine Rime.Keygen.asks_bind (free_via (near_todo p i a r) i) fun y => Rime.Keygen.asks_bind ?_ fun j => asks_map _ ?_
  · rcases y with _ | ⟨b | ⟨c, m, U, k⟩, g⟩
    · trivial
    · trivial
    · exact ⟨trivial, fun _ => trivial⟩
  · cases (job t.2.1 (t.1.1.vk i) i (j.map (·.1)) t.2.2).1.1 with
    | none => exact free_via (near_spill i a r) i
    | some _ => trivial
theorem keeps_stepped (p : Description G) (m : ℕ) (i : Party G) (a : Run G) (r : Reply G) (t : St T) :
    Leaves (fun y => y.2.1.1.runs.length = t.1.1.runs.length) (stepped p m i a r t) :=
  leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => List.length_set ..
theorem free_step (m : ℕ) (r : Reply G) (t : St T) : Rime.Keygen.Asks Free (step (.step m r) t) ∧
    Leaves (fun y => y.2.1.1.runs.length = t.1.1.runs.length) (step (.step m r) t) := by
  rw [step_step]
  split_ifs
  · exact ⟨trivial, rfl⟩
  refine ⟨Rime.Keygen.asks_bind (asks_mono (quiet_brought ..) fun _ => free_of_quiet) fun l => ?_, leaves_bind (leaves_true _) fun l _ => ?_⟩
  · dsimp only
    split
    · trivial
    · split
      · exact free_stepped ..
      · trivial
  · dsimp only
    split
    · rfl
    · split
      · exact keeps_stepped ..
      · rfl

theorem started_spare (p : Description G) (i : Party G) (t : St T) (m : ℕ) : Alike (started p i t) ((started p i t).via (spare m)) := by
  have hX (pid s : Dig) : ((opened (T := T) i pid s).run.via (priv i)).via (spare m) = (opened i pid s).run.via (priv i) :=
    (Rime.Keygen.via_congr (fun z hz => spare_free m hz) (free_via (near_opened i pid s) i)).trans (Identity.via_self _)
  have e : (started p i t).via (spare m) = base (.h (.description p)) >>= fun pid => sample (unif Key) >>= fun _ =>
      (sample (unif Key) >>= fun r => cell (.seed i (.run pid r))) >>= fun s =>
        (fun o => (o.map (·.1), swap (t.1.1.runs ++ [(i, o.map (·.2))]) (pastOf t i o) t)) <$> (opened i pid s).run.via (priv i) := by
    unfold started; simp only [Hop.via_bind, Hop.via_map, hX]; rfl
  rw [e]; unfold started
  exact Alike.bind_right _ fun pid => alike_again _ _
theorem alike_read (c : Call T) (h : ∀ j x, c = .away j x → ∀ z r, x ≠ .run z r) (t : St T) :
    Alike (read call (fun _ => call) c t) (read call spare c t) := by
  unfold read
  by_cases o : c.isOra
  · simp only [o, if_true]; exact .refl _
  simp only [o, Bool.false_eq_true, if_false]
  rw [Identity.via_self]
  have quiet (a : Aside c) : Alike (step c t) ((step c t).via (spare (slot t.1.1 c))) :=
    alike_of_eq ((Rime.Keygen.via_congr (fun z hz => spare_free _ (free_of_quiet hz)) (step_quiet a t)).trans (Identity.via_self _)).symm
  cases c with
  | ora z => exact (o rfl).elim
  | start i =>
    rw [step_start]
    cases t.1.1.description with
    | none => exact .refl _
    | some p =>
      simp only [Option.elim_some]
      split_ifs
      · exact started_spare ..
      · exact .refl _
  | step m r => exact alike_of_eq ((Rime.Keygen.via_congr (fun z hz => spare_free _ hz) (free_step m r t).1).trans (Identity.via_self _)).symm
  | away j x =>
    exact quiet (by cases x <;> first | trivial | exact (h j _ rfl _ _ rfl).elim)
  | name _ => exact quiet trivial
  | recover _ _ => exact quiet trivial
  | request _ _ _ => exact quiet trivial
  | spare _ _ _ => exact quiet trivial
  | adopt _ _ _ => exact quiet trivial
theorem alike_host (c : Call T) (t : St T) : Alike (host call (fun _ => call) c t) (host call spare c t) := by
  cases c
  case away j x =>
    cases x
    case ack gid y =>
      rw [host_ack, host_ack]
      exact Alike.bind_right _ fun y => alike_read _ (fun _ _ e => by cases e; intro _ _ u; cases u) t
    case round U k n e y =>
      rw [host_round, host_round]
      exact Alike.bind_right _ fun y => alike_read _ (fun _ _ e => by cases e; intro _ _ u; cases u) t
    case certify z U pub n sc tl y =>
      rw [host_close, host_close]
      exact Alike.bind_right _ fun y => alike_read _ (fun _ _ e => by cases e; intro _ _ u; cases u) t
    case reopen z U pub n b sg =>
      rw [host_reopen, host_reopen]
      exact alike_read _ (fun _ _ e => by cases e; intro _ _ u; cases u) t
    case run z r => rw [host_run, host_run]
  all_goals rw [host_read, host_read] <;> first | exact alike_read _ (fun _ _ e => by cases e) t | (intro _ _ e; cases e)
theorem alike_played (i : HonestParty G) (A : Attacker T) : Alike (played call (fun _ => call) i A) (played call spare i A) :=
  Alike.bind_right _ fun _ => Alike.bind_left (Alike.serve_host _ (fun c t => alike_host c t) _) _

abbrev Len (t : St T) : ℕ := t.1.1.runs.length
theorem up_att {t : St T} {p : Low T β} (f : β → St T) {k : ℕ} (hk : k ≤ Len t) (a : Rime.Keygen.Asks Free p)
    (l : Leaves (fun y => Len (f y) = Len t) p) : Up (fun y k' => k' ≤ Len (f y)) (p.via att) k :=
  up_mono (fun _ _ h => h.1 ▸ h.2 ▸ hk) (up_plain a l k)
theorem up_read_plain {c : Call T} {t : St T} (m : ℕ) {k : ℕ} (hk : k ≤ Len t) (a : Rime.Keygen.Asks Free (step c t))
    (l : Leaves (fun y => Len y.2 = Len t) (step c t)) : Up (fun y k' => k' ≤ Len y.2) ((step c t).via (mk m)) k := by
  rw [Rime.Keygen.via_congr (fun z hz => mk_free m hz) a]
  exact up_mono (fun _ _ h => h.1 ▸ h.2 ▸ hk) (up_plain a l k)
theorem up_aside {c : Call T} (h : Aside c) (t : St T) (m : ℕ) {k : ℕ} (hk : k ≤ Len t) :
    Up (fun y k' => k' ≤ Len y.2) ((step c t).via (mk m)) k :=
  up_read_plain m hk (asks_mono (step_quiet h t) fun _ => free_of_quiet) (Rime.Keygen.leaves_mono (step_keeps h t) fun _ e => congrArg List.length e)
theorem up_started (p : Description G) (i : Party G) (t : St T) (hm : May i t) {k : ℕ} (hk : k ≤ Len t) :
    Up (fun y k' => k' ≤ Len y.2) ((started p i t).via (mk (Len t))) k := by
  have hX (pid s : Dig) : ((opened (T := T) i pid s).run.via (priv i)).via (mk (Len t)) = ((opened (T := T) i pid s).run.via (priv i)).via att :=
    Rime.Keygen.via_congr (fun z hz => mk_free _ hz) (free_via (near_opened i pid s) i)
  unfold started
  simp only [Hop.via_bind, Hop.via_map, hX]
  refine ⟨trivial, fun pid r => ⟨hk, hm.2.2.1, fun s => ?_⟩⟩
  change Up _ ((fun o => (o.map (·.1), swap (t.1.1.runs ++ [(i, o.map (·.2))]) (pastOf t i o) t)) <$>
    ((opened i pid s).run.via (priv i)).via att) _
  refine up_bind (up_plain (free_via (near_opened i pid s) i) (leaves_true _) _) fun o k' h => ?_
  change k' ≤ Len (swap _ _ t); simp [swap, h.1, Len]
theorem up_host (c : Call T) (t : St T) {k : ℕ} (hk : k ≤ Len t) : Up (fun y k' => k' ≤ Len y.2) (host att mk c t) k := by
  cases c
  case away j x =>
    cases x
    case ack gid y =>
      rw [host_ack]; intro y; unfold read; simp only [Call.isOra, Bool.false_eq_true, if_false]
      exact up_aside (c := .away j (.ack gid y)) trivial _ _ hk
    case round U k' n e y =>
      rw [host_round]; intro y; unfold read; simp only [Call.isOra, Bool.false_eq_true, if_false]
      exact up_aside (c := .away j (.round U k' n e y)) trivial _ _ hk
    case certify z U pub n sc tl y =>
      rw [host_close]; intro y; unfold read; simp only [Call.isOra, Bool.false_eq_true, if_false]
      exact up_aside (c := .away j (.certify z U pub n sc tl y)) trivial _ _ hk
    case reopen z U pub n b sg =>
      rw [host_reopen]; unfold read; simp only [Call.isOra, Bool.false_eq_true, if_false]
      exact up_aside (c := .away j (.reopen z U pub n b sg)) trivial _ _ hk
    case run z r => rw [host_run]; exact hk
  all_goals rw [host_read] <;> first | unfold read | (intro _ _ e; cases e)
  case ora z =>
    simp only [Call.isOra, if_true, step_ora]
    exact up_att (p := (fun v => (v, t)) <$> base (T := T) z) (fun y => y.2) hk (asks_map _ (show Rime.Keygen.Asks Free (base (T := T) z) from ⟨trivial, fun _ => trivial⟩))
      (leaves_map _ fun _ => rfl)
  all_goals simp only [Call.isOra, Bool.false_eq_true, if_false]
  case start i =>
    rw [step_start]
    cases e : t.1.1.description with
    | none => exact hk
    | some p =>
      simp only [Option.elim_some]
      split_ifs with hm
      · exact up_started p i t hm hk
      · exact hk
  case step m r => exact up_read_plain m hk (free_step m r t).1 (free_step m r t).2
  case name p => exact up_aside (c := .name p) trivial _ _ hk
  case recover j r => exact up_aside (c := .recover j r) trivial _ _ hk
  case request n l y => exact up_aside (c := .request n l y) trivial _ _ hk
  case spare n o q => exact up_aside (c := .spare n o q) trivial _ _ hk
  case adopt r q l => exact up_aside (c := .adopt r q l) trivial _ _ hk
theorem up_serve (p : Prog (Call T) Call.Reply α) : ∀ (t : St T) (k : ℕ), k ≤ Len t →
    Up (fun y k' => k' ≤ Len y.2) (p.serve (host att mk) t) k := by
  induction p with
  | ret a => exact fun t k hk => hk
  | draw q f ih => exact fun t k hk b => ih b t k hk
  | ask c f ih => exact fun t k hk => up_bind (up_host c t hk) fun r k' h => ih r.1 r.2 k' h
theorem up_played (i : HonestParty G) (A : Attacker T) : Up (fun _ _ => True) (played att mk i A) 0 := by
  unfold played play opening
  refine up_bind (P := fun y k' => k' ≤ Len y.2) (fun x => ?_) fun y k' h => up_bind (up_serve _ _ _ h) fun r k'' _ => ?_
  · exact Nat.zero_le _
  · unfold closing
    exact up_bind (up_plain (asks_mono (quiet_found _ _) fun _ => free_of_quiet) (leaves_true _) _) fun _ _ _ => trivial

theorem makes : Makes := by
  intro G T C' ld w i A v N fit hv hN
  rw [chance_game, chance_game, Alike.lazy_eq (alike_played i A)]
  have e0 : played call spare i A = (played att mk i A).via w0 := by
    rw [played_via]; rfl
  have e1 : played call named i A = (played att mk i A).via w1 := by
    rw [played_via]; congr 1
    all_goals first | rfl | (funext m z; exact (mk_w1 m z).symm)
  rw [e0, e1]
  have b := lazy_up _ 0 (fun _ => none) (fun _ => none) ∅ (up_played i A) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (by simp)
    (fun _ _ => rfl)
  have p0 : pot G 0 = ((G.W.qRun ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 257 := by simp [pot]
  rw [p0] at b
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
    (by norm_num)⟩) b).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by norm_num)),
    ENNReal.toReal_div]
  simp
end Rime.Estimates.Repair.Still.Identity.Make
namespace Rime.Estimates.Repair.Still.Identity
theorem makes [Spares] : Makes := Make.makes
end Rime.Estimates.Repair.Still.Identity
