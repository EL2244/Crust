import Refine.MoulinMajorityFull.Proof.JoinFrameGood
import Refine.MoulinMajorityFull.Proof.StartOpen
import Moulin.Proof.Chain.GateInst
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Frame
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Msg
variable {G : Setup} {α β : Type} {k : Kit G} {X : Tables} {ch : Pick} {o : Option ℕ} {s : OnState G}
  {w : Wires G} {b b' : Under G} {c : ℕ} {l : Link G}

theorem run_down (x : Vault G) (g : x.Reply → W G β) (f : Feed) : runW k X ch (MoulinMajority.down x >>= g) w b f =
    runW k X ch (g (vaultAt k X ch x b f).1) w (vaultAt k X ch x b f).2.1 (vaultAt k X ch x b f).2.2 := by
  rw [runW_bind]; rfl
theorem run_look (g : (Vault.look : Vault G).Reply → W G β) (f : Feed) :
    ∃ v, v.1.length = b.1.2.runs.length ∧ runW k X ch (MoulinMajority.down .look >>= g) w b f = runW k X ch (g v) w b f :=
  ⟨_, (vault_look b f).2, run_down _ g f⟩
theorem Takes.recs {r} (h : Takes o s c l w b) : Takes o s c l { w with stored := r } b :=
  ⟨⟨⟨h.1.1.1, h.1.1.2.1, { h.1.1.2.2 with }⟩, h.1.2⟩, h.2⟩

theorem partners_after (t : MoulinMajority.Task G) (i j : Party G) (hk : t.slots ≠ 0) (h : j ∈ t.afterCommit.partners i) : j ∈ t.partners i := by
  cases t with
  | batch S key K =>
    rcases K with ⟨K, _ | k, w⟩
    · simp [Task.slots] at hk
    · have hd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
      have hsub : ∀ x, x ∈ (Task.batch S key ⟨K, k + 1, w⟩).afterCommit.partyList ++ (Task.batch S key ⟨K, k + 1, w⟩).afterCommit.receiverList →
          x ∈ S := by
        intro x hx
        simp only [Task.afterCommit, Task.partyList, Task.receiverList, Task.parties, Task.receivers, Task.signers, List.append_nil, Finset.sort_empty,
          Finset.mem_sort, List.mem_toFinset] at hx
        exact (Finset.mem_sort _).1 (List.mem_of_mem_take hx)
      have hsub' : ∀ x, x ∈ (Task.batch S key ⟨K, k + 1, w⟩).afterCommit.dealers → x ∈ S := by
        intro x hx
        simp only [Task.afterCommit, Task.dealers, Task.parties, Task.signers] at hx
        have := List.mem_of_mem_take hx
        rw [Finset.mem_sort, List.mem_toFinset] at this
        exact (Finset.mem_sort _).1 (List.mem_of_mem_take this)
      unfold Task.partners at h ⊢
      have hji : j ≠ i := fun e => by
        subst e
        split_ifs at h
        · exact (List.Nodup.not_mem_erase (List.Nodup.sublist (List.Sublist.refl _) (by
            simp only [Task.afterCommit, Task.partyList, Task.receiverList, Task.parties, Task.receivers, Task.signers, List.append_nil, Finset.sort_empty]
            exact Finset.sort_nodup _ _))) h
        · exact (List.Nodup.not_mem_erase (by
            simp only [Task.afterCommit, Task.dealers, Task.parties, Task.signers]
            exact (Finset.sort_nodup _ _).sublist (List.take_sublist _ _))) h
      have hjS : j ∈ S := by
        split_ifs at h
        · exact hsub j (List.mem_of_mem_erase h)
        · exact hsub' j (List.mem_of_mem_erase h)
      rw [if_pos (Or.inr (by simp [Task.slots]))]
      simp only [Task.partyList, Task.receiverList, Task.parties, Task.receivers, Finset.sort_empty, List.append_nil]
      exact (List.Nodup.mem_erase_iff hd).2 ⟨hji, (Finset.mem_sort _).2 hjS⟩
  | _ => simp [Task.slots] at hk

theorem safe_post (t x r bad) (ht : t = l.task) (hn : 1 ≤ l.n) :
    Safe' k X ch o s (Takes o s c l) (replyPost c t l x r bad) := fun w b f h => by
  subst ht
  unfold replyPost
  obtain ⟨v, hv, e⟩ := run_look (k := k) (X := X) (ch := ch) (w := w) (b := b) _ f
  rw [e, run_down]
  have step := calm_step (k := k) (X := X) (ch := ch) l r ⟨fun _ => none, l.received x, bad⟩ b f
  generalize vaultAt k X ch (.step l r _) b f = y at step ⊢
  obtain ⟨u, hu, e⟩ := run_look (k := k) (X := X) (ch := ch) (w := w) (b := y.2.1) _ y.2.2
  rw [e]
  have slot := h.1.below step (.inr rfl)
  have named : Named l y.2.1 := (h.2 hn).below step
  have namedL : Named (if v.1.length < u.1.length ∧ l.task.slots ≠ 0 then { l with task := l.task.afterCommit, n := 17 } else l) y.2.1 := by
    split_ifs with hp
    · exact fun j hj => named j (partners_after _ _ _ hp.2 hj)
    · exact named
  have key (L : Link G) (hN : Named L y.2.1) (i j p) : Takes o s c
      { L with runBelow := (if v.1.length < u.1.length then .inr v.1.length else l.runBelow), live := i, taken := j, picks := p } w y.2.1 := by
    refine ⟨?_, fun _ => hN⟩
    dsimp only
    split
    · next lt => exact .fresh h.1.1 slot.1 slot.2.1 (by show ¬ _ < _; omega) (by show _ < _; omega)
    · exact slot
  dsimp only
  split
  · rw [runW_bind, runW_modify]; exact safe_put _ _ _ _ (key _ namedL _ _ _).recs
  · exact safe_put _ _ _ _ (key _ namedL _ _ _)

theorem safe_pre (p q) {κ : MoulinMajority.Task G → Link G → Cut G → Broadcast G → Finset (Party G) → W G Bytes}
    (hκ : ∀ t (l : Link G) x r bad i j, t = l.task → 1 ≤ l.n →
      Safe' k X ch o s (Takes o s c l) (κ t { l with ditherSalt := i, audited := j } x r bad)) :
    Safe' k X ch o s (Takes o s c l) (replyPre k l c p q κ) := fun w b f h => by
  unfold replyPre
  rw [runW_bind, runW_get]
  refine Safe'.bind lasting_takes (.need _) (fun _ w b f h => ?_) w b f h
  rw [runW_bind, runW_modify]
  refine (?_ : Safe' k X ch o s (Takes o s c l) _) _ b f ⟨Slot.set (l := { l with isOpen := false }) h.1 h.2, h.2⟩
  have keyed {l₁ : Link G} {x z} {g : Link G → W G Bytes} (e : l₁.runBelow = l.runBelow)
      (hg : ∀ l', l'.task = l₁.task → l'.n = l₁.n → Safe' k X ch o s (Takes o s c l') (g l')) :
      Safe' k X ch o s (Takes o s c l) (l₁.keyed k x z >>= g) :=
    .step lasting_takes (.keyed l₁ x z) fun l' w b f h =>
      hg l' h.2.2.1 h.2.2.2.2.1 w b f ⟨(h.2.1.trans e) ▸ h.1.1, fun _ => h.2.2.2.2.2⟩
  have later {g : Link G → W G Bytes} {i j} (n : ¬ l.n + 1 = 1)
      (hg : ∀ l', l'.task = l.task → l'.n = l.n + 1 → Safe' k X ch o s (Takes o s c l') (g l')) :
      Safe' k X ch o s (Takes o s c l) (pure { l with sid := i, n := l.n + 1, digest := j } >>= g) :=
    fun w b f h => by rw [runW_bind]; exact hg { l with sid := i, n := l.n + 1, digest := j } rfl rfl w b f ⟨h.1, fun _ => h.2 (by omega)⟩
  split
  swap
  · exact .last lasting_takes (.fail (Q := fun _ _ => True))
  dsimp only
  repeat' first
    | with_reducible exact hκ _ _ _ _ _ _ _ rfl (Nat.le_add_left 1 _)
    | with_reducible exact hκ _ _ _ _ _ _ _ hkt.symm (by rw [hkn]; exact Nat.le_add_left 1 _)
    | (with_reducible refine Safe'.bind lasting_takes ?_ fun _ => ?_
       focus (guard_target = Quiet _ _ _ (MoulinMajority.down _) _; exact .sec _ _))
    | with_reducible refine keyed rfl fun _ hkt hkn => ?_
    | with_reducible refine later ‹_› fun _ hkt hkn => ?_
    | (with_reducible refine Safe'.bind lasting_takes ?_ fun _ => ?_
       focus with_reducible first
        | exact .need _ | exact .entry _ _ _ | exact .spoiled _ _ | exact .hash _ _ | exact .pure _)
    | split
theorem safe_reply (p q) : Safe' k X ch o s (Takes o s c l) (l.reply k c p q) := by
  rw [reply_pre_post]
  exact safe_pre p q fun t l x r bad i j ht hn w b f h => safe_post (l := { l with ditherSalt := i, audited := j }) t x r bad ht hn w b f h

theorem good_reply (p q) (h : Good (some c) s w b) (f) :
    Good (some c) s (runW k X ch (act k (.reply c p q)) w b f).1.2 (runW k X ch (act k (.reply c p q)) w b f).2.1 := by
  simp only [act]
  rw [runW_bind, runW_get]
  dsimp only
  split
  · next l hl => exact safe_reply p q w b f ⟨.of h rfl hl, h.2.1 c l hl⟩
  · exact h
theorem good_stop (h : Good (some c) s w b) (f) :
    Good (some c) s (runW k X ch (act k (.abort c)) w b f).1.2 (runW k X ch (act k (.abort c)) w b f).2.1 := by
  simp only [act]
  rw [runW_bind, runW_get]
  dsimp only
  split
  swap
  · exact h
  next l hl =>
  refine Safe'.bind lasting_takes (.need _) (fun _ w b f h => ?_) w b f ⟨.of h rfl hl, h.2.1 c l hl⟩
  rw [runW_bind, runW_modify]
  dsimp only
  rw [run_down]
  have := ((Slot.set (l := { l with isOpen := false }) h.1 h.2).below (vault_stop_state (k := k) (X := X) (ch := ch) l b f).1 (.inr rfl)).1
  split <;> exact this
theorem good_online (data) (h : Good (some c) s w b) (hw : s.1.1.links.length ≤ w.links.length) (f) :
    Good (some c) s (runW k X ch (act k (.sign c data)) w b f).1.2 (runW k X ch (act k (.sign c data)) w b f).2.1 := by
  simp only [act]
  rw [runW_bind, runW_get]
  dsimp only
  split
  swap
  · exact h
  next l hl =>
  split
  swap
  · exact h
  next rid ts msg e he =>
  have hat : l.runBelow = .inr e := (Prod.mk.inj he).2
  rw [runW_bind, runW_need]
  split_ifs
  swap
  · exact h
  dsimp only
  obtain ⟨v, hv, q⟩ := run_look (k := k) (X := X) (ch := ch) (w := w) (b := b) _ f
  rw [q, run_down]
  obtain ⟨step, more⟩ := vault_online (k := k) (X := X) (ch := ch) e (ts.tail.map (·.val)) msg b f
  generalize vaultAt k X ch (.sign e _ msg) b f = y at step more ⊢
  have good := ((Slot.of h rfl hl).below step (.inr (hat ▸ rfl))).1
  split
  swap
  · exact good
  next m hm =>
  have slot : Slot (some c) s w.links.length (.inr v.1.length) w y.2.1 :=
    .fresh h good (.inr hw) (by show ¬ _ < _; omega) (by have := more m hm; show _ < _; omega)
  refine Safe'.bind (P := fun w' b => w' = w ∧ Takes (some c) s w.links.length { l with runBelow := .inr v.1.length } w b)
    ⟨fun _ _ x => x.1 ▸ x.2.1.1, fun _ _ _ x e => ⟨x.1, lasting_takes.2 _ _ _ x.2 e⟩⟩ (.hash _ _) (fun _ _ b f x => ?_) _ _ _
    ⟨rfl, slot, fun n => Named.below (h.2.1 c l hl n) step⟩
  rw [runW_bind]
  refine safe_put _ _ b f ⟨Slot.snoc ?_ ?_, x.2.2⟩
  exacts [x.2.1, x.2.2]

theorem good_rest (j parts t keys) (h : Good none s w b) (hw : s.1.1.links.length ≤ w.links.length) (f) :
    Good none s (runW k X ch (openRest k w j parts t keys) w b f).1.2 (runW k X ch (openRest k w j parts t keys) w b f).2.1 := by
  unfold openRest
  rw [run_down, vault_count]
  dsimp only
  rw [run_down]
  obtain ⟨step, more⟩ := vault_start (k := k) (X := X) (ch := ch) (a := none) j t b f
  generalize vaultAt k X ch (.start j t) b f = y at step more ⊢
  have good := lasting_good.2 _ _ _ h step
  split
  swap
  · exact good
  next m hm =>
  have slot : Slot none s w.links.length (.inl b.1.1.runs.length) w y.2.1 :=
    .fresh h good (.inr hw) (lt_irrefl _) (more m hm)
  have L : Lasting none s fun w' b' => w' = w ∧ Slot none s w.links.length (.inl b.1.1.runs.length) w b' :=
    ⟨fun _ _ x => x.1 ▸ x.2.1, fun _ _ _ x e => ⟨x.1, x.2.below e (.inl rfl)⟩⟩
  refine Safe'.bind L (.sec _ _) (fun _ => Safe'.bind L (.mapM (fun _ => (Quiet.need _).bind fun _ => (Quiet.sec _ _).bind fun _ => ?_) _)
    fun _ => ?_) _ _ _ ⟨rfl, slot⟩
  · split
    exacts [.pure _, .fail]
  split
  on_goal 1 => refine Safe'.bind L (.sec _ _) fun _ => ?_
  all_goals
    refine Safe'.bind L (.sec _ _) fun _ => Safe'.bind L (.mapM (fun _ => by exact .sec _ _) _) ?_
    rintro _ _ b' f ⟨rfl, x⟩
    rw [runW_bind, runW_modify]
    refine safe_put _ _ b' f ⟨Slot.snoc ?_ ?_, nofun⟩
    exacts [x, nofun]
theorem good_start (j data) (h : Good none s w b) (hw : s.1.1.links.length ≤ w.links.length) (f) :
    Good none s (runW k X ch (act k (.start j data)) w b f).1.2 (runW k X ch (act k (.start j data)) w b f).2.1 := by
  simp only [act]
  rw [opening_eq, runW_bind, runW_get]
  have L : Lasting none s fun w' b' => w' = w ∧ Good none s w b' :=
    ⟨fun _ _ x => x.1 ▸ x.2, fun _ _ _ x e => ⟨x.1, lasting_good.2 _ _ _ x.2 e⟩⟩
  refine (?_ : Safe' k X ch none s (fun w' b' => w' = w ∧ Good none s w b') _) w b f ⟨rfl, h⟩
  unfold openWith
  dsimp only
  repeat' first
    | with_reducible exact .last L (.fail (Q := fun _ _ => True))
    | (with_reducible refine Safe'.bind L ?_ fun _ => ?_
       focus with_reducible first | exact .need _ | exact .keyHash _ | exact .pure _)
    | split
  all_goals
    rintro _ b f ⟨rfl, x⟩
    exact good_rest _ _ _ _ x hw f
theorem Good.wire (h : Good none s w b) {w' : Wires G} (e : w'.links = w.links) : Good none s w' b := by
  obtain ⟨hA, hN, hF⟩ := h
  refine ⟨?_, ?_, ?_, ?_, hF.kems, hF.pairs, hF.names, hF.seeds, nofun⟩
  · simpa only [Apart, joined, e] using hA
  · simpa only [NamesIn, joined, e] using hN
  · simpa only [joined, e] using hF.links
  · simpa only [joined, e] using hF.length
theorem lasting_at : Lasting none s fun w' b' => w' = w ∧ Good none s w b' :=
  ⟨fun _ _ x => x.1 ▸ x.2, fun _ _ _ x e => ⟨x.1, lasting_good.2 _ _ _ x.2 e⟩⟩
theorem good_committee (ρ data) (h : Good none s w b) (f) :
    Good none s (runW k X ch (act k (.committee ρ data)) w b f).1.2 (runW k X ch (act k (.committee ρ data)) w b f).2.1 := by
  simp only [act]
  rw [runW_bind, runW_get]
  refine Safe'.bind lasting_at (.hash _ _) (fun _ => .bind lasting_at (.need _) fun _ _ b f x => ?_) w b f ⟨rfl, h⟩
  rw [runW_bind]
  exact x.2.wire rfl
theorem good_outside (i ct y a d lo hi) (h : Good none s w b) (f) : Good none s
    (runW k X ch (act k (.outside i ct y a d lo hi)) w b f).1.2 (runW k X ch (act k (.outside i ct y a d lo hi)) w b f).2.1 := by
  simp only [act]
  rw [runW_bind, runW_get]
  refine Safe'.bind lasting_at (by cases y <;> exact .hash _ _) (fun _ => .bind lasting_at (.need _) fun _ _ b f x => ?_) w b f ⟨rfl, h⟩
  rw [runW_bind]
  exact Safe'.last lasting_good (.sec _ _) _ b f (x.2.wire rfl)
theorem good_fn (g : Fun) (b : Under G) (f) : Below none b (runC ch (vaultAt k X ch) (callFun g) b f).2.1 := by
  cases g with
  | g s y =>
    simp only [callFun, runC]
    split
    · exact (calm_sec _ _ b f).trans (calm_ora (k := k) _ _ _)
    · exact calm_sec _ rfl b f
  | _ => exact calm_sec _ rfl b f
theorem good_refused (c : ℕ) (o : Party G) (h : Good none s w b) (f) :
    Good none s (runW k X ch (act k (.refused c o)) w b f).1.2 (runW k X ch (act k (.refused c o)) w b f).2.1 := by
  simp only [act]
  rw [runW_bind, runW_get]
  dsimp only
  split
  · next l hl =>
    refine Safe'.bind lasting_good (.need _) (fun _ w b f h => ?_) w b f h
    refine Safe'.last (Q := fun _ _ => True) lasting_good ?_ w b f h
    apply Quiet.map
    apply Quiet.mapM
    intro x
    exact Quiet.sec _ _
  · exact h
theorem good_move (hA : Apart s) (hN : NamesIn s) (x : ByteMove G) (f : Feed) :
    Good (movedAt x) s (wireAt k X ch x s.1.1 (s.1.2.2, s.2) f).2.1.1 (wireAt k X ch x s.1.1 (s.1.2.2, s.2) f).2.1.2 := by
  have h := Good.start (o := movedAt x) hA hN
  cases x with
  | ora z => exact h
  | fn g =>
    have := lasting_good.2 _ _ _ h (good_fn (k := k) (X := X) (ch := ch) g _ f)
    simp only [wireAt, Wires.answer]
    rw [map_eq_pure_bind, runC_bind]
    exact this
  | committee ρ data => exact good_committee ρ data h f
  | outside i ct y a d lo hi => exact good_outside i ct y a d lo hi h f
  | start j data => exact good_start j data h le_rfl f
  | reply c p q => exact good_reply p q h f
  | abort c => exact good_stop h f
  | sign c data => exact good_online data h le_rfl f
  | hedge y n => exact lasting_good.2 _ _ _ h (calm_sec (k := k) (X := X) (ch := ch) (.hedge y n) rfl _ f)
  | refused c o => exact good_refused c o h f
end Refine.MoulinMajorityFull.Frame
