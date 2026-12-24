import MoulinHelped.Threshold.Proof.Back
import MoulinHelped.Witness.Runs.LiarsHost2
import MoulinHelped.Witness.Runs.ReqTop
open MoulinHelped.Approvals MoulinHelped.ByteMove.Tie MoulinHelped.Lineage MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Threshold
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Mch MoulinHelped.Approvals.Core
open MoulinHelped.ByteMove.Tie (Plain)
open MoulinHelped.Approvals (Does Flew Moved)
open MoulinHelped.Linking (passAt)
variable {G : Setup} {o : Oracles} {z z' : GameState G}

def AllPlain (z : GameState G) : Prop := (∀ a ∈ Approvals.early z, ByteMove.Tie.Plain a.2) ∧ ∀ a ∈ late z, ByteMove.Tie.Plain a.2
theorem plain_set {l : List (Party G × Transcript G)} {e : ℕ} {j d r} (h : l[e]? = some (j, d))
    (u : ∀ a ∈ l.set e (j, ⟨d.task, r :: d.past⟩), ByteMove.Tie.Plain a.2) : r.request.1 = [] ∧ ∀ a ∈ l, ByteMove.Tie.Plain a.2 := by
  have v := u _ (mem_set_self h)
  refine ⟨v r List.mem_cons_self, fun a m => ?_⟩
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 m
  by_cases c : e = n
  · subst c; cases h.symm.trans hn; exact fun x m => v x (List.mem_cons_of_mem _ m)
  · exact u a (List.mem_of_getElem? (by rw [List.getElem?_set_ne c, hn]))
theorem plain_back {x y} (mv : Approvals.Moved x z y z') (h : AllPlain z') : AllPlain z := by
  have app {l : List (Party G × Transcript G)} {b} (u : ∀ a ∈ l ++ [b], ByteMove.Tie.Plain a.2) : ∀ a ∈ l, ByteMove.Tie.Plain a.2 := fun a m => u a (List.mem_append_left _ m)
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _)
  · exact ⟨mv.2.elim (fun u => u.2 ▸ h.1) fun u => app (u.2.1 ▸ h.1), late_same mv.1 ▸ h.2⟩
  · rcases mv with u | ⟨j, d, a, e, u⟩
    · exact ⟨u.2.1 ▸ h.1, late_same u.2.2 ▸ h.2⟩
    · exact ⟨(plain_set a (e ▸ h.1)).2, u.elim (fun u => late_same u.1 ▸ h.2) fun u => app (u.2.2.1 ▸ h.2)⟩
  · exact ⟨mv.1 ▸ h.1, late_same mv.2 ▸ h.2⟩
  · exact (show z' = z from mv) ▸ h
  · exact (show z' = z from mv) ▸ h
  · exact ⟨mv.1 ▸ h.1, mv.2.elim (fun u => u.2 ▸ h.2) fun ⟨_, _, a, e, _⟩ => (plain_set a (e ▸ h.2)).2⟩
  · exact ⟨mv.1 ▸ h.1, mv.2.2.elim (fun u => u.2 ▸ h.2) fun ⟨_, _, _, _, _, e, _⟩ => app (e ▸ h.2)⟩
  · exact (show z' = z from mv) ▸ h
  · exact ⟨mv.1 ▸ h.1, mv.2.2.elim (fun u => u.2 ▸ h.2) fun ⟨_, _, _, _, _, e, _⟩ => app (e ▸ h.2)⟩
  · exact ⟨mv.1 ▸ h.1, mv.2.2.elim (fun u => u.2 ▸ h.2) fun ⟨_, _, a, _, e, _⟩ => (plain_set a (e ▸ h.2)).2⟩
  · exact (show z' = z from mv) ▸ h
theorem plays_step (hG : G.Ok) {x y} (i : Core.Inv z) (d : Does o x z y z') (h : AllPlain z') (p : Plays o z) : Plays o z' := by
  by_cases q : Unnamed x
  · exact .step p q d
  rcases x with _ | ⟨e, r, pr⟩ | _ | _ | (_ | ⟨e, r, pr⟩ | _ | _ | _ | ⟨e, r, pr⟩ | _) <;> try exact (q trivial).elim
  rotate_left
  · rcases (Core.step hG _ z y z' i d).2.2 with u | ⟨_, _, a, u, -⟩
    exacts [u.2 ▸ p, (q (plain_set a (u ▸ h.2)).1).elim]
  · rcases (Core.step hG _ z y z' i d).2.2.2 with u | ⟨_, _, a, -, u, -⟩
    exacts [u.2 ▸ p, (q (plain_set a (u ▸ h.2)).1).elim]
  obtain ⟨w, s⟩ := z
  rcases hh : w.hears e r pr with _ | v
  · rw [show z' = (w, s) from does_at (U := fun r => (r.1.2, r.2) = (w, s)) d (by rw [answer_reply_none _ _ _ hh]; exact at_pure rfl)]
    exact p
  obtain ⟨a, ha, ⟨x, rfl, -⟩ | ⟨k, m, b, l, hk, hm, rfl, -⟩⟩ := Core.hears_some hh
  · have e' := does_at (U := fun r => (r.1.2, r.2) = ({ w with runs := w.runs.set e { a with wait := none } }, s)) d
      (by rw [answer_reply_word _ _ _ ha hh]; exact at_pure rfl)
    obtain ⟨⟨y', z₁⟩, m⟩ := (fixed o (core (.abort e) (w, s))).support_nonempty
    obtain ⟨-, u⟩ | ⟨a', u, v⟩ := stop_runs m
    · cases ha.symm.trans u
    cases ha.symm.trans u
    exact .step (x := .abort e) p trivial (by rw [show z' = z₁ from e'.trans v.symm]; exact m)
  refine (q (plain_set (l := Core.seen w) (j := a.party) (d := a.transcript) (e := e) (by simp [Core.seen, ha]) ?_).1).elim
  rw [← does_at (U := fun y => Core.seen y.1.2 = (Core.seen w).set e (a.party, ⟨a.transcript.task, r :: a.transcript.past⟩)) d ?_]
  · exact h.1
  rw [answer_reply _ _ _ ha hh]
  obtain ⟨m', b', hm', g⟩ := i.waits a (List.mem_of_getElem? ha) k hk
  rw [hm] at hm'; cases hm'
  refine at_then o (P := fun y => y.1.runs = w.runs ∧ y.2 = s) ?_ fun w₁ s₁ u => ?_
  · unfold World.drawn
    rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
    · exact at_pure ⟨rfl, rfl⟩
    · dsimp only; split_ifs
      exacts [at_pure ⟨rfl, rfl⟩, at_map (at_map (at_any fun _ => ⟨rfl, rfl⟩))]
  obtain ⟨e₁, rfl⟩ := u
  refine at_then o (P := fun y => y.2 = s₁) ?_ fun v s₂ u => ?_
  · split_ifs
    exacts [at_map (at_any fun _ => rfl), at_pure rfl]
  obtain rfl : s₂ = s₁ := u
  exact (at_settleE o (a := heard a r pr v) (e₁ ▸ i.waits) i.runs rfl (g.2.2 r l)).mono fun y u => u.1.trans (by rw [Core.seen, e₁]; rfl)
def Few' (z : GameState G) : Prop := (∀ a ∈ Approvals.early z, a.2.task matches .keygen _) →
  (late z).length ≤ (Approvals.early z).countP (fun a => passAt a.2.task ≤ a.2.past.length) ∧ ∀ a ∈ late z, a.2.task matches .keygen _
theorem few_next {x y} (mv : Approvals.Moved x z y z') (h : Few' z) : Few' z' := fun all => by
  rcases x with _ | ⟨e, r, p⟩ | _ | _ | (_ | _ | _ | _ | _ | _ | _)
  · rw [late_same mv.1]
    rcases mv.2 with u | u
    · rw [u.2] at all ⊢; exact h all
    · rw [u.2.1] at all ⊢
      exact (h fun a m => all a (List.mem_append_left _ m)).imp_left fun v => v.trans (by simp)
  · rcases mv with u | ⟨j, d, a, e₁, u⟩
    · rw [u.2.1] at all ⊢; rw [late_same u.2.2]; exact h all
    have mk : d.task matches .keygen _ := all _ (e₁ ▸ mem_set_self a)
    obtain ⟨v, v'⟩ := h fun b m => by
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 m
      by_cases c : e = n
      · subst c; cases a.symm.trans hn; exact mk
      · exact all b (List.mem_of_getElem? (by rw [e₁, List.getElem?_set_ne c, hn]))
    obtain ⟨lt, ea⟩ := List.getElem?_eq_some_iff.1 a
    have pos (k : passAt d.task ≤ d.past.length) : 0 < (Approvals.early z).countP fun a => passAt a.2.task ≤ a.2.past.length :=
      List.countP_pos_iff.2 ⟨_, List.mem_of_getElem? a, decide_eq_true k⟩
    rw [e₁, List.countP_set lt, ea]
    simp only [decide_eq_true_eq, List.length_cons]
    rcases u with u | ⟨n, -, u, -⟩
    · rw [late_same u.1]; refine ⟨?_, v'⟩
      split_ifs with k k' <;> first | omega | (have := pos k; omega)
    · rw [u, if_neg (by omega), if_pos (by omega)]
      refine ⟨by simp; omega, fun b m => (List.mem_append.1 m).elim (v' b) fun m => ?_⟩
      rw [List.mem_singleton.1 m, Transcript.after_t]
      rcases ht : d.task with _ | _ | _ <;> simp only [ht] at mk ⊢ <;> first | rfl | cases mk
  · rw [late_same mv.2, mv.1]; exact h (mv.1 ▸ all)
  · rw [show z' = z from mv] at all ⊢; exact h all
  · rw [show z' = z from mv] at all ⊢; exact h all
  · obtain ⟨v, v'⟩ := h (mv.1 ▸ all)
    rcases mv.2 with u | ⟨j, d, a, e, -⟩
    · rw [u.2]; exact ⟨v, v'⟩
    · rw [e, mv.1, List.length_set]
      exact ⟨v, fun b m => (List.mem_or_eq_of_mem_set m).elim (v' b) fun c => c ▸ v' (j, d) (List.mem_of_getElem? a)⟩
  · obtain ⟨v, v'⟩ := h (mv.1 ▸ all)
    rcases mv.2.2 with u | ⟨-, j, d, a, bt, -⟩
    · rw [u.2]; exact ⟨v, v'⟩
    · have := v' _ (List.mem_of_getElem? a)
      rcases ht : d.task with _ | _ | _ <;> simp only [ht] at bt this <;> first | exact Bool.noConfusion bt | exact Bool.noConfusion this
  · rw [show z' = z from mv] at all ⊢; exact h all
  · obtain ⟨v, v'⟩ := h (mv.1 ▸ all)
    rcases mv.2.2 with u | ⟨-, j, d, a, bt, -⟩
    · rw [u.2]; exact ⟨v, v'⟩
    · have := v' _ (List.mem_of_getElem? a)
      rcases ht : d.task with _ | _ | _ <;> simp only [ht] at bt this <;> first | exact Bool.noConfusion bt | exact Bool.noConfusion this
  · obtain ⟨v, v'⟩ := h (mv.1 ▸ all)
    rcases mv.2.2 with u | ⟨j, d, a, bt, -⟩
    · rw [u.2]; exact ⟨v, v'⟩
    · have := v' _ (List.mem_of_getElem? a)
      rcases ht : d.task with _ | _ | _ <;> simp only [ht] at bt this <;> first | exact Bool.noConfusion bt | exact Bool.noConfusion this
  · rw [show z' = z from mv] at all ⊢; exact h all
theorem path_plays (hG : G.Ok) {u v : Play G} {xs} (h : Witness.Path Task.plan o u xs v) (i : Core.Inv (u.1, u.2.1)) (f : Few' (u.1, u.2.1)) :
    Few' (v.1, v.2.1) ∧ (AllPlain (v.1, v.2.1) → AllPlain (u.1, u.2.1) ∧ (Plays o (u.1, u.2.1) → Plays o (v.1, v.2.1))) := by
  induction h with
  | nil => exact ⟨f, fun p => ⟨p, id⟩⟩
  | cons x u r y xs v m _ ih =>
    have d : Does o x (u.1, u.2.1) r (y.1, y.2.1) := by
      obtain ⟨r₁, m₁, e⟩ := (PMF.mem_support_map_iff _ _ _).1 m
      rw [← answer_φ] at m₁
      obtain ⟨r₀, m₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m₁
      cases e
      unfold Does host; rw [Hop.fixed_map]
      exact (PMF.mem_support_map_iff _ _ _).2 ⟨r₀, m₀, rfl⟩
    obtain ⟨i', mv⟩ := Core.step hG x _ r _ i d
    obtain ⟨a, b⟩ := ih i' (few_next mv f)
    exact ⟨a, fun p => ⟨plain_back mv (b p).1, fun q => (b p).2 (plays_step hG i d (b p).1 q)⟩⟩

open MoulinHelped.Witness in
theorem plain_D {T δ} (n : ℕ) : ByteMove.Tie.Plain (Witness.D mk0 T δ keyR n) := by
  induction n with
  | zero => nofun
  | succ n ih =>
    intro r m
    rw [Witness.D, L_succ, List.reverse_append] at m
    rcases List.mem_cons.1 m with rfl | m
    · show (keyR n).request.1 = []
      unfold keyR; split_ifs <;> rfl
    · exact ih r m
open MoulinHelped.Witness in
theorem keyIsBorn : KeyIsBorn := by
  obtain ⟨T, δ, N, κ₀, key, -, he, hl⟩ := key_values_at Chain.table fun _ _ _ _ => rfl
  generalize Chain.table = g at hl
  generalize (fun _ : Party (trio 1) => κ₀) = κ at he hl
  generalize (fun _ : Party (trio 1) => (0 : MoulinMajority.Vals)) = wd at hl
  have hold : (Task.keygen 0 : Task (trio 1)).parties = univ := trio_on_zero
  have hcard : #(Task.keygen 0 : Task (trio 1)).parties = 3 := by rw [hold]; exact Finset.card_fin 3
  have hN : N - 1 + 1 = N := by have := he.long; omega
  have hen := enters_list g T δ keyR (N - 1) κ wd hl.wide (univ.sort (· ≤ ·)) GameState.init.2
  rw [hN] at hen
  have num (j : Party (trio 1)) : numbered (Task.keygen 0 : Task (trio 1)) (World.empty : World (trio 1)).runs.length j = j.val := by
    simp only [numbered, World.empty, List.length_nil, zero_add, hold]
    rw [Fin.sort_univ]; exact List.idxOf_finRange j
  obtain ⟨xs, w', hp, hw, hlen, -⟩ := early_path g (.keygen 0) T δ keyR pins he.dith (by rfl) mk0_ok he.long he.calm κ
    (fun j _ => he.done j) World.empty GameState.init.2 false _ (fun j _ => rfl) (by rw [hcard]; simp [trio, World.empty])
    (fun j _ _ => by simp [World.empty, Task.cap, trio]) (by simp [World.empty]) (by simp [World.empty])
    (fun j _ => ⟨by rw [(he.nonce j).1, num], fun j' i h => by have := (he.nonce j).2 j' i h; rw [hcard]; simp [World.empty]; omega⟩)
    (by rw [hold]; exact hen)
  have hs0 := lhalf_zero g T δ keyR N κ wd { GameState.init.2 with runs := GameState.init.2.runs ++ ((univ.sort (· ≤ ·)).map fun j =>
    keyRun0 (.keygen 0) (Witness.D (.keygen 0) T δ keyR N) ((entryAt (.keygen 0) T δ keyR [] (N - 1) j (κ j)).out + Pi.single .wideMask (wd j)) j) }
    (by simp [GameState.init, keepK])
  obtain ⟨ys, sM, hp', hsM⟩ := late_rounds g δ (.keygen 0) univ (keepK T δ keyR N κ wd) (fun _ => 0) (Witness.D (.keygen 0) T δ keyR N)
    (keyQ (.keygen 0) (Witness.D (.keygen 0) T δ keyR N)) T pins he.dith (by rfl) (fun j => j.val) Fin.val_injective.injOn hl.calm w' false
    9 0 _ (by omega) hs0
  obtain ⟨few, back⟩ := path_plays (trio_ok 1) (Path.append g hp hp') inv_init.duty fun _ => ⟨le_rfl, nofun⟩
  have three : w'.runs.length = 3 := by rw [hlen, hcard]; rfl
  have early (a) (m : a ∈ Approvals.early (w', sM)) : ∃ n, a.2 = Witness.D mk0 T δ keyR n := by
    obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mb
    have := hw.runs ⟨i, hi.trans_eq three⟩ (hold ▸ mem_univ _)
    rw [num, List.getElem?_eq_getElem hi] at this
    exact ⟨_, (congrArg (·.transcript) (Option.some.inj this)).trans (runAt_dg ..)⟩
  have len : sM.runs.length ≤ 3 := by
    have := (few fun a m => by obtain ⟨n, e⟩ := early a m; rw [e]; rfl).1.trans List.countP_le_length
    simpa [late, Approvals.early, three] using this
  have dl (n) : ByteMove.Tie.Plain (Dl g mk0 univ (keepK T δ keyR N κ wd) (Witness.D mk0 T δ keyR N) (keyQ mk0 (Witness.D mk0 T δ keyR N)) n) := by
    induction n with
    | zero => exact plain_D N
    | succ n ih => exact List.forall_mem_cons.2 ⟨rfl, ih⟩
  obtain ⟨c, rc, e, keys⟩ := converse _ g (w', sM) (trio_ok 1) ((back ⟨fun a m => let ⟨n, e⟩ := early a m; e ▸ plain_D n, fun a m => by
    obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mb
    have := hsM.runs ⟨i, hi.trans_le len⟩ (mem_univ _)
    rw [List.getElem?_eq_getElem hi] at this
    rw [Option.some.inj this, (lrun_seat ..).2.2]; exact dl _⟩).2 .init)
  obtain ⟨m, hm, sh, st⟩ := hl.store ⟨0, by decide⟩
  obtain ⟨h, p, -⟩ := keys _ (hsM.recs _ (mem_univ _) m (by simpa using hm) key sh st)
  exact ⟨_, g, c, h, trio_ok 1, rc, p⟩
end MoulinHelped.Threshold
