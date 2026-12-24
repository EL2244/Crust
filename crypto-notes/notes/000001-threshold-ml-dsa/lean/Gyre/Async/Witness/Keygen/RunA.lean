import Gyre.Async.Proof.Runs.RunEcho
import Gyre.Async.Witness.Keygen.Upto
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async
namespace JoinRun.Kg
section
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
section Frames
variable {c : Ctx K A ℕ}
theorem deliver_one {σ : State ℕ A} {jb : Job ℕ A} (h : JobOk c σ jb) : ∃ σ', Upto c Faults.none 2 σ σ' ∧
    (∀ pid, σ'.running pid = (σ.running pid).map (addMem (jb.adds pid))) ∧ σ'.sigs = σ.sigs ∧
    σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧ (c.NoLuck σ → c.NoLuck σ') := by
  obtain ⟨xs, hxs, ⟨shs, hls⟩, hmade, hsent, hgreet, hps⟩ := h.sender
  obtain ⟨xr, hxr, ⟨shr, hlr⟩, hpr, hfirst⟩ := h.receiver
  obtain ⟨⟨vj, hvj⟩, ⟨vl, hvl⟩⟩ := h.lives
  have h1 := send_frame hxs hls hmade hsent hgreet
  set σ1 := σ.add jb.spid xs { facts := [.sent jb.s jb.l jb.pay], posts := (framed jb.s jb.j jb.l jb.pay).toList }
  have hxr1 : σ1.running jb.rpid = some xr := by rw [running_add_other (Ne.symm h.ne)]; exact hxr
  have hfr : framed jb.s jb.j jb.l jb.pay = some (xr.party, .frame jb.fr) := by
    simp [framed, hpr, Job.fr]
  have hnet : σ1.net[σ.net.length]? = some ⟨jb.spid, xs.party, (xr.party, .frame jb.fr)⟩ := by
    simp [σ1, net_add, hfr]
  have h2 := arrive_frame (c := c) hxr1 hnet rfl (by simpa [Job.fr] using hlr) (by simpa [Job.fr] using h.positions)
    (by simpa [Job.fr] using hps) (by simp [Job.fr, hvj, hvl]) (by simpa [Job.fr] using h.stmt)
    (by simpa [Job.fr] using h.deal) (by simpa [Job.fr] using hfirst)
  refine ⟨_, (Upto.act h1).trans (Upto.act h2), fun pid => ?_, rfl, ?_, ?_, fun hL => ?_⟩
  · by_cases er : pid = jb.rpid
    · subst er
      rw [running_add_self hxr1, hxr]
      simp [Job.adds, addMem, h.ne, Job.fr]
    · rw [running_add_other er]
      by_cases es : pid = jb.spid
      · subst es
        rw [running_add_self hxs, hxs]
        simp [Job.adds, addMem, Ne.symm er]
      · rw [running_add_other es]
        cases σ.running pid <;> simp [Job.adds, Ne.symm er, Ne.symm es, addMem]
  · simp [σ1, State.add]
  · simp [σ1, net_add]
  · exact noLuck_add hxr1 (noLuck_add hxs hL (by simp [loud])) (by simp [loud])
theorem deliver_all : ∀ (jobs : List (Job ℕ A)) (σ : State ℕ A), (∀ jb ∈ jobs, JobOk c σ jb) →
    (jobs.map fun jb => (jb.spid, jb.s, jb.l, jb.pay)).Nodup →
    (jobs.map fun jb => (jb.rpid, jb.s, jb.j, jb.pay.name)).Nodup →
    ∃ σ', Upto c Faults.none (2 * jobs.length) σ σ' ∧
      (∀ pid, σ'.running pid = (σ.running pid).map (addMem (jobs.reverse.flatMap (·.adds pid)))) ∧
      σ'.sigs = σ.sigs ∧ σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧ (c.NoLuck σ → c.NoLuck σ')
  | [], σ, _, _, _ => ⟨σ, .refl .., fun pid => by cases σ.running pid <;> simp [addMem],
      rfl, rfl, List.prefix_refl _, id⟩
  | jb :: rest, σ, hok, hs, hr => by
    obtain ⟨σ1, h1, hrun1, hsig1, hlen1, hnet1, hL1⟩ := deliver_one (hok jb List.mem_cons_self)
    rw [List.map_cons, List.nodup_cons] at hs hr
    have hs' := hs
    have hr' := hr
    obtain ⟨σ', h2, hrun2, hsig2, hlen2, hnet2, hL2⟩ := deliver_all rest σ1
      (fun jb' hm => jobOk_after (hok jb' (List.mem_cons_of_mem _ hm)) hrun1
        (fun e => hs'.1 (List.mem_map.2 ⟨jb', hm, e.symm⟩)) (fun e => hr'.1 (List.mem_map.2 ⟨jb', hm, e.symm⟩)))
      hs'.2 hr'.2
    refine ⟨σ', (h1.trans h2).mono (by rw [List.length_cons]; omega), fun pid => ?_, hsig2.trans hsig1, hlen2.trans hlen1, hnet1.trans hnet2,
      fun hL => hL2 (hL1 hL)⟩
    rw [hrun2, hrun1]
    cases σ.running pid <;> simp [addMem_addMem, List.reverse_cons, List.flatMap_append]
theorem all_act : ∀ (acts : List (ℕ × Local ℕ A × Res ℕ A)) (σ : State ℕ A),
    (∀ a ∈ acts, ∃ x, σ.running a.1 = some x ∧ c.act Faults.none (c.auth σ) x a.2.1 = some a.2.2) →
    (acts.map (·.1)).Nodup → (∀ a ∈ acts, a.2.2.sigs = []) → (∀ a ∈ acts, Nice (.loc a.1 a.2.1)) →
    ∃ σ', Upto c Faults.none acts.length σ σ' ∧
      (∀ pid, σ'.running pid = (σ.running pid).map (addMem ((acts.filter (·.1 = pid)).flatMap (·.2.2.facts)))) ∧
      σ'.sigs = σ.sigs ∧ σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧
      (c.NoLuck σ → (∀ a ∈ acts, ∀ y ∈ a.2.2.facts, Quiet c y) → c.NoLuck σ')
  | [], σ, _, _, _, _ => ⟨σ, .refl .., fun pid => by cases σ.running pid <;> simp [addMem],
      rfl, rfl, List.prefix_refl _, fun h _ => h⟩
  | a :: rest, σ, hok, hn, hs, hN => by
    obtain ⟨x, hx, hr⟩ := hok a List.mem_cons_self
    rw [List.map_cons, List.nodup_cons] at hn
    set σ1 := σ.add a.1 x a.2.2
    have h1 : c.step Faults.none (.loc a.1 a.2.1) σ = some σ1 := step_loc hx hr
    have hsig1 : σ1.sigs = σ.sigs := by simp [σ1, sigs_add, hs a List.mem_cons_self]
    have hrun1 : ∀ pid, pid ≠ a.1 → σ1.running pid = σ.running pid := fun pid h => running_add_other h
    obtain ⟨σ', h2, hrun2, hsig2, hlen2, hnet2, hL2⟩ := all_act rest σ1 (fun b hb => by
        obtain ⟨y, hy, hb'⟩ := hok b (List.mem_cons_of_mem _ hb)
        have hne : b.1 ≠ a.1 := fun e => hn.1 (e ▸ List.mem_map_of_mem hb)
        have ha : c.auth σ1 = c.auth σ := by
          funext q b'; unfold Ctx.auth; rw [hsig1]
        exact ⟨y, by rw [hrun1 _ hne]; exact hy, by rw [ha]; exact hb'⟩)
      hn.2 (fun b hb => hs b (List.mem_cons_of_mem _ hb)) (fun b hb => hN b (List.mem_cons_of_mem _ hb))
    refine ⟨σ', ((Upto.act h1 (hN a List.mem_cons_self)).trans h2).mono (by rw [List.length_cons]; omega), fun pid => ?_, hsig2.trans hsig1, ?_, ?_, fun hL hq => hL2
      (noLuck_add_quiet hx hL (hq a List.mem_cons_self)) (fun b hb => hq b (List.mem_cons_of_mem _ hb))⟩
    · rw [hrun2]
      by_cases e : pid = a.1
      · subst e
        rw [running_add_self hx, hx]
        have : rest.filter (·.1 = a.1) = [] := List.filter_eq_nil_iff.2 fun b hb => by
          simp only [decide_eq_true_eq]
          intro e
          exact hn.1 (e ▸ List.mem_map_of_mem (f := fun x => x.1) hb)
        simp [this, addMem]
      · rw [hrun1 _ e]
        cases σ.running pid <;> simp [Ne.symm e]
    · rw [hlen2]; simp [σ1, State.add]
    · exact (List.prefix_append _ _).trans hnet2
end Frames
end
section
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ}
section Arrivals
theorem arrive_one {σ : State ℕ A} {a : Arr ℕ A} (h : ArrOk c σ a) : ∃ σ', Upto c Faults.none 1 σ σ' ∧
    (∀ pid, σ'.running pid = (σ.running pid).map (addMem (a.adds pid))) ∧ σ'.net = σ.net ∧ σ'.sigs = σ.sigs ∧
    σ'.procs.length = σ.procs.length ∧ (c.NoLuck σ → c.NoLuck σ') := by
  obtain ⟨x, sh, hx, hlive, hfirst, ev, hnet, hto, hp⟩ := h.recv
  have h1 := arrive_frame (c := c) hx hnet hto hlive h.src (by rw [hp]; exact h.party) h.lives h.stmt h.deal hfirst
  refine ⟨_, Upto.act h1, fun pid => ?_, by simp [State.add], by simp [State.add], by simp [State.add],
    fun hL => noLuck_add hx hL (by simp [loud])⟩
  by_cases e : pid = a.rpid
  · subst e
    rw [running_add_self hx, hx]
    simp [Arr.adds, addMem]
  · rw [running_add_other e]
    cases σ.running pid <;> simp [Arr.adds, Ne.symm e, addMem]
theorem arrive_all : ∀ (arrs : List (Arr ℕ A)) (σ : State ℕ A), (∀ a ∈ arrs, ArrOk c σ a) →
    (arrs.map fun a => (a.rpid, a.fr.sid, a.fr.src, a.fr.pay.name)).Nodup →
    ∃ σ', Upto c Faults.none arrs.length σ σ' ∧
      (∀ pid, σ'.running pid = (σ.running pid).map (addMem (arrs.reverse.flatMap (·.adds pid)))) ∧
      σ'.net = σ.net ∧ σ'.sigs = σ.sigs ∧ σ'.procs.length = σ.procs.length ∧ (c.NoLuck σ → c.NoLuck σ')
  | [], σ, _, _ => ⟨σ, .refl .., fun pid => by cases σ.running pid <;> simp [addMem], rfl, rfl, rfl,
      id⟩
  | a :: rest, σ, hok, hr => by
    obtain ⟨σ1, h1, hrun1, hnet1, hsig1, hlen1, hL1⟩ := arrive_one (hok a List.mem_cons_self)
    rw [List.map_cons, List.nodup_cons] at hr
    have hr' := hr
    obtain ⟨σ', h2, hrun2, hnet2, hsig2, hlen2, hL2⟩ := arrive_all rest σ1
      (fun a' hm => arrOk_after (hok a' (List.mem_cons_of_mem _ hm)) hrun1 hnet1
        (fun e => hr'.1 (List.mem_map.2 ⟨a', hm, e.symm⟩))) hr'.2
    refine ⟨σ', (h1.trans h2).mono (by rw [List.length_cons]; omega), fun pid => ?_, hnet2.trans hnet1, hsig2.trans hsig1, hlen2.trans hlen1, hL2 ∘ hL1⟩
    rw [hrun2, hrun1]
    cases σ.running pid <;> simp [addMem_addMem, List.reverse_cons, List.flatMap_append]
end Arrivals
section Deals
theorem deliverD_one {σ : State ℕ A} {jb : DJob ℕ A} (h : DJobOk c σ jb) : ∃ σ', Upto c Faults.none 2 σ σ' ∧
    (∀ pid, σ'.running pid = (σ.running pid).map (addMem (jb.adds pid))) ∧ σ'.sigs = σ.sigs ∧
    σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧ (c.NoLuck σ → c.NoLuck σ') := by
  obtain ⟨xs, hxs, ⟨shs, hls⟩, hmade, hsent, hgreet, hps⟩ := h.sender
  obtain ⟨xr, hxr, ⟨shr, hlr⟩, hpr, hframe, hhd⟩ := h.receiver
  obtain ⟨⟨vj, hvj⟩, ⟨vl, hvl⟩⟩ := h.lives
  have h1 := send_frame hxs hls hmade hsent hgreet
  set σ1 := σ.add jb.spid xs { facts := [.sent jb.s jb.l jb.pay], posts := (framed jb.s jb.j jb.l jb.pay).toList }
  have hxr1 : σ1.running jb.rpid = some xr := by rw [running_add_other (Ne.symm h.ne)]; exact hxr
  have hfr : framed jb.s jb.j jb.l jb.pay = some (xr.party, .frame jb.fr) := by
    simp [framed, hpr, DJob.fr]
  have hnet : σ1.net[σ.net.length]? = some ⟨jb.spid, xs.party, (xr.party, .frame jb.fr)⟩ := by
    simp [σ1, net_add, hfr]
  have h2 := arrive_deal_frame (c := c) (H := jb.H) (key := jb.key) (item := jb.item) hxr1 hnet rfl rfl
    (by simpa [DJob.fr] using hlr) (by simpa [DJob.fr] using h.positions) (by simpa [DJob.fr] using hps)
    (by simp [DJob.fr, hvj, hvl]) (by simpa [DJob.fr] using hframe) (by simpa [DJob.fr] using hhd)
  refine ⟨_, (Upto.act h1).trans (Upto.act h2), fun pid => ?_, by simp [σ1, State.add], ?_, ?_,
    fun hL => noLuck_add hxr1 (noLuck_add hxs hL (by simp [loud])) (by simp [loud])⟩
  · by_cases er : pid = jb.rpid
    · subst er
      rw [running_add_self hxr1, hxr]
      simp [DJob.adds, addMem, h.ne, DJob.fr]
    · rw [running_add_other er]
      by_cases es : pid = jb.spid
      · subst es
        rw [running_add_self hxs, hxs]
        simp [DJob.adds, addMem, Ne.symm er]
      · rw [running_add_other es]
        cases σ.running pid <;> simp [DJob.adds, Ne.symm er, Ne.symm es, addMem]
  · simp [σ1, State.add]
  · simp [σ1, net_add]
theorem deliver_deals : ∀ (jobs : List (DJob ℕ A)) (σ : State ℕ A), (∀ jb ∈ jobs, DJobOk c σ jb) →
    (jobs.map fun jb => (jb.spid, jb.s, jb.l, jb.pay)).Nodup →
    (jobs.map fun jb => (jb.rpid, jb.s, jb.j, jb.pay.name)).Nodup →
    ∃ σ', Upto c Faults.none (2 * jobs.length) σ σ' ∧
      (∀ pid, σ'.running pid = (σ.running pid).map (addMem (jobs.reverse.flatMap (·.adds pid)))) ∧
      σ'.sigs = σ.sigs ∧ σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧ (c.NoLuck σ → c.NoLuck σ')
  | [], σ, _, _, _ => ⟨σ, .refl .., fun pid => by cases σ.running pid <;> simp [addMem],
      rfl, rfl, List.prefix_refl _, id⟩
  | jb :: rest, σ, hok, hs, hr => by
    obtain ⟨σ1, h1, hrun1, hsig1, hlen1, hnet1, hL1⟩ := deliverD_one (hok jb List.mem_cons_self)
    rw [List.map_cons, List.nodup_cons] at hs hr
    have hs' := hs
    have hr' := hr
    obtain ⟨σ', h2, hrun2, hsig2, hlen2, hnet2, hL2⟩ := deliver_deals rest σ1
      (fun jb' hm => dJobOk_after (hok jb' (List.mem_cons_of_mem _ hm)) hrun1
        (fun e => hs'.1 (List.mem_map.2 ⟨jb', hm, e.symm⟩)) (fun e => hr'.1 (List.mem_map.2 ⟨jb', hm, e.symm⟩)))
      hs'.2 hr'.2
    refine ⟨σ', (h1.trans h2).mono (by rw [List.length_cons]; omega), fun pid => ?_, hsig2.trans hsig1, hlen2.trans hlen1,
      hnet1.trans hnet2, hL2 ∘ hL1⟩
    rw [hrun2, hrun1]
    cases σ.running pid <;> simp [addMem_addMem, List.reverse_cons, List.flatMap_append]
end Deals
end
section
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ}
theorem openJoin_one {σ : State ℕ A} {s : Sid ℕ A} {pids : ℕ → ℕ} {xs : ℕ → Proc ℕ A} {sh : ℕ → Share A}
    (hS : Setting c σ s pids xs sh) {k : ℕ} (hk : k < 4) {σk : State ℕ A} (hx : σk.running (pids k) = some (xs k)) :
    ∃ σ', Upto c Faults.none 2 σk σ' ∧ σ'.running (pids k) = some (joinedProc s (xs k) k (sh k)) ∧
      (∀ pid, pid ≠ pids k → σ'.running pid = σk.running pid) ∧ σ'.net = σk.net ++ helloEvs s (pids k) k ∧
      σ'.sigs = σk.sigs ∧ σ'.procs.length = σk.procs.length ∧ (c.NoLuck σk → c.NoLuck σ') := by
  have hv : c.valid Faults.none (c.auth σk) s.hd.sequencer ((xs k).logs s.hd.sequencer) (.opn s) = true := by
    simp [Ctx.valid, hS.opn]
  have h1 := step_read (c := c) hx hv
  have hup : (xs k).up = true := by
    simp only [State.running, Option.filter_eq_some_iff] at hx
    exact hx.2
  have hx1 : ({ σk with procs := σk.procs.set (pids k) (readProc (xs k) s.hd.sequencer (.opn s)) } :
      State ℕ A).running (pids k) = some (readProc (xs k) s.hd.sequencer (.opn s)) :=
    running_set_self hx hup
  have hposn : positionIn s.committee (xs k).party = some (k + 1) := by
    rw [hS.committee, hS.party k hk]
    interval_cases k <;> rfl
  have hcur : c.current (readProc (xs k) s.hd.sequencer (.opn s)) s = true := by
    simp [Ctx.current, Proc.lg, readProc, logWith, hS.log k hk, Log.isOpen, Log.certified]
  have hjoin := act_join (c := c)
    (au := c.auth ({ σk with procs := σk.procs.set (pids k) (readProc (xs k) s.hd.sequencer (.opn s)) } : State ℕ A))
    (x := (readProc (xs k) s.hd.sequencer (.opn s))) (s := s) (k := k) (sh := sh k) hposn (hS.share k hk)
    hcur (hS.life k hk) (hS.approve k hk) (hS.clean k hk)
  have h2 := step_loc hx1 hjoin
  have h1' : c.step Faults.none (Act.read (pids k) s.hd.sequencer (Entry.opn s)) σk =
      some { σk with procs := σk.procs.set (pids k) (readProc (xs k) s.hd.sequencer (.opn s)) } := by
    rw [h1]; rfl
  refine ⟨_, (Upto.act h1').trans (Upto.act h2), ?_, fun pid hne => ?_, ?_, ?_, ?_,
    fun hL => noLuck_add hx1 (noLuck_read hx hL) (by simp [loud])⟩
  · rw [running_add_self hx1]
    rfl
  · rw [running_add_other hne, running_set_other hne]
  · simp [State.add, helloEvs, readProc, hS.party k hk]
  · simp [State.add]
  · simp [State.add]
theorem openJoin_upto {σ : State ℕ A} {s : Sid ℕ A} {pids : ℕ → ℕ} {xs : ℕ → Proc ℕ A} {sh : ℕ → Share A}
    (hS : Setting c σ s pids xs sh) : ∀ n ≤ 4, ∃ σn, Upto c Faults.none (2 * n) σ σn ∧
      (∀ k < 4, σn.running (pids k) = some (if k < n then joinedProc s (xs k) k (sh k) else xs k)) ∧
      (∀ pid, (∀ k < 4, pid ≠ pids k) → σn.running pid = σ.running pid) ∧
      σn.net = σ.net ++ (List.range n).flatMap (fun k => helloEvs s (pids k) k) ∧ σn.sigs = σ.sigs ∧
      σn.procs.length = σ.procs.length ∧ (c.NoLuck σ → c.NoLuck σn)
  | 0, _ => ⟨σ, .refl .., fun k hk => by simp [hS.run k hk], fun _ _ => rfl, by simp, rfl, rfl, id⟩
  | n + 1, hn => by
    obtain ⟨σn, h1, hrun, hoth, hnet, hsig, hlen, hL⟩ := openJoin_upto hS n (by omega)
    have hx : σn.running (pids n) = some (xs n) := by rw [hrun n (by omega), if_neg (by omega)]
    obtain ⟨σ', h2, hrun', hoth', hnet', hsig', hlen', hL'⟩ := openJoin_one hS (by omega : n < 4) hx
    refine ⟨σ', (h1.trans h2).mono, fun k hk => ?_, fun pid hp => ?_, ?_, hsig'.trans hsig, hlen'.trans hlen, hL' ∘ hL⟩
    · by_cases e : k = n
      · subst e
        rw [hrun', if_pos (by omega)]
      · have hne : pids k ≠ pids n := fun h => e (hS.inj k hk n (by omega) h)
        rw [hoth' _ hne, hrun k hk]
        by_cases hkn : k < n
        · rw [if_pos hkn, if_pos (by omega)]
        · rw [if_neg hkn, if_neg (by omega)]
    · rw [hoth' _ (hp n (by omega)), hoth pid hp]
    · rw [hnet', hnet, List.range_succ, List.flatMap_append, List.append_assoc]
      simp
end
section
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ}
theorem enter {σ : State ℕ A} {s : Sid ℕ A} {pids : ℕ → ℕ} {xs : ℕ → Proc ℕ A} {sh : ℕ → Share A}
    (hS : Setting c σ s pids xs sh) : ∃ σ', Upto c Faults.none 100 σ σ' ∧
      (∀ k < 4, σ'.running (pids k) = some (helloProc s xs sh k)) ∧
      (∀ pid, (∀ k < 4, pid ≠ pids k) → σ'.running pid = σ.running pid) ∧ σ'.sigs = σ.sigs ∧
      σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧ (c.NoLuck σ → c.NoLuck σ') := by
  obtain ⟨σA, h1, hrunA, hothA, hnetA, hsigA, hlenA, hLA⟩ := openJoin_upto hS 4 le_rfl
  have hrunA' : ∀ k < 4, σA.running (pids k) = some (joinedProc s (xs k) k (sh k)) := fun k hk => by
    rw [hrunA k hk, if_pos hk]
  have hnet' : σA.net = σ.net ++ pairs.map fun p =>
      ⟨pids p.1, p.1, (p.2, .frame (pairFrame s (fun k => (xs k).life) p.1 p.2 .hello))⟩ := by
    rw [hnetA, helloNet hS]
  obtain ⟨hn, hf, hm⟩ := hS.four
  have hp : ∀ l, s.party l = (⟨[0, 1, 2, 3], 1, 3⟩ : Committee ℕ).party l := fun l => by rw [Sid.party, hS.committee]
  have hl0 : s.life 1 = some (xs 0).life := hS.life 0 (by norm_num)
  have hl1 : s.life 2 = some (xs 1).life := hS.life 1 (by norm_num)
  have hl2 : s.life 3 = some (xs 2).life := hS.life 2 (by norm_num)
  have hl3 : s.life 4 = some (xs 3).life := hS.life 3 (by norm_num)
  have hok : ∀ a ∈ helloArrs s pids (fun k => (xs k).life) σ.net.length, ArrOk c σA a := by
    intro a ha
    obtain ⟨⟨⟨j, l⟩, t⟩, hpt, rfl⟩ := List.mem_map.1 ha
    obtain ⟨-, ht, hx⟩ := List.mem_zipIdx hpt
    simp only [Nat.sub_zero, pairs, List.length_cons, List.length_nil] at hx ht
    have hjl : j < 4 ∧ l < 4 ∧ j ≠ l ∧ pairs[t]? = some (j, l) := by
      interval_cases t <;> simp_all [pairs]
    obtain ⟨hj, hl, hne, hpt'⟩ := hjl
    have hlive := live_joinedProc hS hl
    refine ⟨⟨joinedProc s (xs l) l (sh l), sh l, hrunA' l hl, by simpa [pairFrame] using hlive,
      by simp [Proc.frame, pairFrame, frames_joinedProc hS hl], ⟨pids j, j, (l, .frame (pairFrame s (fun k => (xs k).life) j l .hello))⟩,
      ?_, by simp [joinedProc, hS.party l hl], rfl⟩, by simp [pairFrame, hne], ?_, ?_, fun st => by simp [pairFrame], rfl⟩
    · rw [hnet', List.getElem?_append_right (by simp)]
      simp [hpt']
    · interval_cases j <;> simp [pairFrame, hp, Committee.party]
    · interval_cases j <;> interval_cases l <;> simp [pairFrame, hl0, hl1, hl2, hl3] at hne ⊢
  have hnd : ((helloArrs s pids (fun k => (xs k).life) σ.net.length).map
      fun a => (a.rpid, a.fr.sid, a.fr.src, a.fr.pay.name)).Nodup := by
    have h01 := pids_ne hS.inj (by norm_num : 0 < 4) (by norm_num : 1 < 4) (by norm_num)
    have h02 := pids_ne hS.inj (by norm_num : 0 < 4) (by norm_num : 2 < 4) (by norm_num)
    have h03 := pids_ne hS.inj (by norm_num : 0 < 4) (by norm_num : 3 < 4) (by norm_num)
    have h12 := pids_ne hS.inj (by norm_num : 1 < 4) (by norm_num : 2 < 4) (by norm_num)
    have h13 := pids_ne hS.inj (by norm_num : 1 < 4) (by norm_num : 3 < 4) (by norm_num)
    have h23 := pids_ne hS.inj (by norm_num : 2 < 4) (by norm_num : 3 < 4) (by norm_num)
    simp [helloArrs, pairs, List.zipIdx_cons, pairFrame, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
      h12.symm, h13.symm, h23.symm]
  obtain ⟨σ', h2, hrun', hnet2, hsig2, hlen2, hL2⟩ := arrive_all _ σA hok hnd
  refine ⟨σ', (h1.trans h2).mono (by simp [helloArrs, pairs]), fun k hk => ?_, fun pid hpid => ?_, hsig2.trans hsigA, hlen2.trans hlenA, ?_, hL2 ∘ hLA⟩
  · rw [hrun', hrunA' k hk, helloArrs_adds hS.inj hk]
    rfl
  · rw [hrun', hothA pid hpid]
    have : (helloArrs s pids (fun k => (xs k).life) σ.net.length).reverse.flatMap (·.adds pid) = [] := by
      refine List.flatMap_eq_nil_iff.2 fun a ha => ?_
      obtain ⟨⟨⟨j, l⟩, t⟩, hpt, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
      obtain ⟨-, ht, hx⟩ := List.mem_zipIdx hpt
      simp only [Nat.sub_zero, pairs, List.length_cons, List.length_nil] at hx ht
      have hl : l < 4 := by interval_cases t <;> simp_all
      simp [Arr.adds, Ne.symm (hpid l hl)]
    rw [this]
    cases σ.running pid <;> simp [addMem]
  · rw [hnet2, hnetA]
    exact List.prefix_append _ _
end
section
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ}
theorem pairs4_length : pairs4.length = 12 := rfl
theorem members_act {σ : State ℕ A} {p : ℕ → ℕ} {x : ℕ → Proc ℕ A}
    (hinj : ∀ j ∈ positions4, ∀ k ∈ positions4, p j = p k → j = k) (hrun : ∀ j ∈ positions4, σ.running (p j) = some (x j))
    (b : ℕ → Local ℕ A) (r : ℕ → Res ℕ A)
    (hact : ∀ j ∈ positions4, c.act Faults.none (c.auth σ) (x j) (b j) = some (r j)) (hsig : ∀ j ∈ positions4, (r j).sigs = [])
    (hN : ∀ i j, Nice (.loc i (b j)) := by intros; trivial) :
    ∃ σ', Upto c Faults.none 100 σ σ' ∧ (∀ j ∈ positions4, σ'.running (p j) = some (addMem (r j).facts (x j))) ∧
      (∀ pid, (∀ j ∈ positions4, pid ≠ p j) → σ'.running pid = σ.running pid) ∧ σ'.sigs = σ.sigs ∧
      σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧
      (c.NoLuck σ → (∀ j ∈ positions4, ∀ y ∈ (r j).facts, loud y = false) → c.NoLuck σ') := by
  obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ := all_act (c := c) (acts4 p b r) σ
    (fun a ha => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
      exact ⟨x j, hrun j hj, hact j hj⟩)
    (by
      simp only [acts4, List.map_map, Function.comp_def]
      exact List.Nodup.map_on (fun j hj k hk e => hinj j hj k hk e) (by decide))
    (fun a ha => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
      exact hsig j hj)
    (fun a ha => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha; exact hN _ j)
  refine ⟨σ', h1.mono (by simp [acts4, positions4]), fun j hj => ?_, fun pid hpid => ?_, h3, h4, h5, fun hL hq => h6 hL fun a ha y hy => ?_⟩
  · rw [h2, hrun j hj, acts4_filter_self hinj b r hj]; rfl
  · rw [h2, acts4_filter_other b r hpid]
    cases σ.running pid <;> simp [addMem]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    exact .inl (hq j hj y hy)
theorem members_deliver {σ : State ℕ A} {p : ℕ → ℕ} {y : ℕ → Proc ℕ A} (s : Sid ℕ A) (pay : ℕ → ℕ → Pay ℕ A)
    (hinj : ∀ j ∈ positions4, ∀ k ∈ positions4, p j = p k → j = k) (hrun : ∀ j ∈ positions4, σ.running (p j) = some (y j))
    (hlive : ∀ j ∈ positions4, ∃ sh, c.live (y j) s = some (j, sh)) (hparty : ∀ j ∈ positions4, s.party j = some (y j).party)
    (hlife : ∀ j ∈ positions4, ∃ v, s.life j = some v)
    (hmade : ∀ q ∈ pairs4, (y q.1).has (.made s q.2 (pay q.1 q.2)) = true)
    (hsent : ∀ q ∈ pairs4, (y q.1).has (.sent s q.2 (pay q.1 q.2)) = false)
    (hgreet : ∀ q ∈ pairs4, (y q.1).frames s q.2 ≠ [])
    (hfirst : ∀ q ∈ pairs4, (y q.2).frame s q.1 (pay q.1 q.2).name = none)
    (hstmt : ∀ j k st, pay j k ≠ .stmt st) (hdeal : ∀ j k, (pay j k).dealerHd = none) :
    ∃ σ', Upto c Faults.none 100 σ σ' ∧ ∃ G : ℕ → List (Fact ℕ A),
      (∀ k ∈ positions4, σ'.running (p k) = some (addMem (G k) (y k))) ∧
      (∀ q ∈ pairs4, Fact.got s q.1 (pay q.1 q.2) ∈ G q.2) ∧
      (∀ k ∈ positions4, ∀ z ∈ G k, (∃ j, (j, k) ∈ pairs4 ∧ z = .got s j (pay j k)) ∨
        ∃ l, (k, l) ∈ pairs4 ∧ z = .sent s l (pay k l)) ∧
      (∀ pid, (∀ j ∈ positions4, pid ≠ p j) → σ'.running pid = σ.running pid) ∧ σ'.sigs = σ.sigs ∧
      σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧ (c.NoLuck σ → c.NoLuck σ') := by
  have hok : ∀ jb ∈ jobs4 p s pay, JobOk c σ jb := by
    intro jb hjb
    obtain ⟨⟨j, k⟩, hq, rfl⟩ := List.mem_map.1 hjb
    obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq
    exact ⟨fun e => hjk (hinj j hj k hk e), hjk, ⟨y j, hrun j hj, hlive j hj, hmade _ hq, hsent _ hq, hgreet _ hq,
      hparty j hj⟩, ⟨y k, hrun k hk, hlive k hk, hparty k hk, hfirst _ hq⟩, ⟨hlife j hj, hlife k hk⟩, hstmt j k,
      hdeal j k⟩
  have hn1 : ((jobs4 p s pay).map fun jb => (jb.spid, jb.s, jb.l, jb.pay)).Nodup := by
    simp only [jobs4, List.map_map, Function.comp_def]
    refine List.Nodup.map_on (fun q hq q' hq' e => ?_) pairs4_nodup
    simp only [Prod.mk.injEq] at e
    obtain ⟨hj, hk, -⟩ := mem_pairs4.1 hq
    obtain ⟨hj', hk', -⟩ := mem_pairs4.1 hq'
    exact Prod.ext (hinj _ hj _ hj' e.1) e.2.2.1
  have hn2 : ((jobs4 p s pay).map fun jb => (jb.rpid, jb.s, jb.j, jb.pay.name)).Nodup := by
    simp only [jobs4, List.map_map, Function.comp_def]
    refine List.Nodup.map_on (fun q hq q' hq' e => ?_) pairs4_nodup
    simp only [Prod.mk.injEq] at e
    obtain ⟨hj, hk, -⟩ := mem_pairs4.1 hq
    obtain ⟨hj', hk', -⟩ := mem_pairs4.1 hq'
    exact Prod.ext e.2.2.1 (hinj _ hk _ hk' e.1)
  obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ := deliver_all (c := c) (jobs4 p s pay) σ hok hn1 hn2
  refine ⟨σ', h1.mono (by simp [jobs4, pairs4_length]), fun k => (jobs4 p s pay).reverse.flatMap (·.adds (p k)), fun k hk => ?_, fun q hq => ?_,
    fun k hk z hz => ?_, fun pid hpid => ?_, h3, h4, h5, h6⟩
  · rw [h2, hrun k hk]; rfl
  · refine List.mem_flatMap.2 ⟨⟨p q.1, p q.2, s, q.1, q.2, pay q.1 q.2⟩, List.mem_reverse.2 (List.mem_map.2 ⟨q, hq, rfl⟩),
      ?_⟩
    simp [Job.adds]
  · obtain ⟨jb, hjb, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨⟨j, l⟩, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hjb)
    obtain ⟨hj, hl, -⟩ := mem_pairs4.1 hq
    rcases adds_cases hz with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · have := hinj _ hl _ hk e
      subst this
      exact .inl ⟨j, hq, rfl⟩
    · have := hinj _ hj _ hk e
      subst this
      exact .inr ⟨l, hq, rfl⟩
  · rw [h2]
    have : (jobs4 p s pay).reverse.flatMap (·.adds pid) = [] := by
      refine List.flatMap_eq_nil_iff.2 fun jb hjb => ?_
      obtain ⟨⟨j, l⟩, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hjb)
      obtain ⟨hj, hl, -⟩ := mem_pairs4.1 hq
      simp [Job.adds, Ne.symm (hpid j hj), Ne.symm (hpid l hl)]
    rw [this]
    cases σ.running pid <;> simp [addMem]
theorem act_on {σ : State ℕ A} {p : ℕ → ℕ} {x : ℕ → Proc ℕ A} (S : List ℕ) (hS : S.Nodup)
    (hinj : ∀ j ∈ S, ∀ k ∈ S, p j = p k → j = k) (hrun : ∀ j ∈ S, σ.running (p j) = some (x j))
    (b : ℕ → Local ℕ A) (r : ℕ → Res ℕ A)
    (hact : ∀ j ∈ S, c.act Faults.none (c.auth σ) (x j) (b j) = some (r j)) (hsig : ∀ j ∈ S, (r j).sigs = [])
    (hN : ∀ i j, Nice (.loc i (b j)) := by intros; trivial) :
    ∃ σ', Upto c Faults.none S.length σ σ' ∧ (∀ j ∈ S, σ'.running (p j) = some (addMem (r j).facts (x j))) ∧
      (∀ pid, (∀ j ∈ S, pid ≠ p j) → σ'.running pid = σ.running pid) ∧ σ'.sigs = σ.sigs ∧
      σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧
      (c.NoLuck σ → (∀ j ∈ S, ∀ y ∈ (r j).facts, Quiet c y) → c.NoLuck σ') := by
  have hfilt : ∀ j ∈ S, ((S.map fun j => (p j, b j, r j)).filter (·.1 = p j)).flatMap (·.2.2.facts) = (r j).facts := by
    intro j hj
    have : (S.map fun j => (p j, b j, r j)).filter (·.1 = p j) = [(p j, b j, r j)] := by
      simp only [List.filter_map, Function.comp_def]
      have e : S.filter (fun k => decide (p k = p j)) = [j] := by
        rw [List.filter_congr (q := fun k => decide (k = j)) fun k hk => by
          simp only [decide_eq_decide]
          exact ⟨fun e => hinj k hk j hj e, fun e => e ▸ rfl⟩]
        rw [List.filter_eq, List.count_eq_one_of_mem hS hj, List.replicate_one]
      rw [e]; rfl
    rw [this]; simp
  obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ := all_act (c := c) (S.map fun j => (p j, b j, r j)) σ
    (fun a ha => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
      exact ⟨x j, hrun j hj, hact j hj⟩)
    (by
      simp only [List.map_map, Function.comp_def]
      exact List.Nodup.map_on (fun j hj k hk e => hinj j hj k hk e) hS)
    (fun a ha => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
      exact hsig j hj)
    (fun a ha => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha; exact hN _ j)
  refine ⟨σ', h1.mono (by simp), fun j hj => ?_, fun pid hpid => ?_, h3, h4, h5, fun hL hq => h6 hL fun a ha => ?_⟩
  · rw [h2, hrun j hj, hfilt j hj]; rfl
  · rw [h2]
    have : (S.map fun j => (p j, b j, r j)).filter (·.1 = pid) = [] := by
      simp only [List.filter_eq_nil_iff, List.mem_map]
      rintro _ ⟨j, hj, rfl⟩
      simpa using (hpid j hj).symm
    rw [this]
    cases σ.running pid <;> simp [addMem]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    exact hq j hj
theorem deliver_on {σ : State ℕ A} {p : ℕ → ℕ} {y : ℕ → Proc ℕ A} (s : Sid ℕ A) (pay : ℕ → ℕ → Pay ℕ A)
    (Q : List (ℕ × ℕ)) (hQ : Q.Nodup) (hQ4 : ∀ q ∈ Q, q ∈ pairs4)
    (hinj : ∀ j ∈ positions4, ∀ k ∈ positions4, p j = p k → j = k) (hrun : ∀ j ∈ positions4, σ.running (p j) = some (y j))
    (hlive : ∀ j ∈ positions4, ∃ sh, c.live (y j) s = some (j, sh)) (hparty : ∀ j ∈ positions4, s.party j = some (y j).party)
    (hlife : ∀ j ∈ positions4, ∃ v, s.life j = some v)
    (hmade : ∀ q ∈ Q, (y q.1).has (.made s q.2 (pay q.1 q.2)) = true)
    (hsent : ∀ q ∈ Q, (y q.1).has (.sent s q.2 (pay q.1 q.2)) = false)
    (hgreet : ∀ q ∈ Q, (y q.1).frames s q.2 ≠ [])
    (hfirst : ∀ q ∈ Q, (y q.2).frame s q.1 (pay q.1 q.2).name = none)
    (hstmt : ∀ j k st, pay j k ≠ .stmt st) (hdeal : ∀ j k, (pay j k).dealerHd = none) :
    ∃ σ', Upto c Faults.none 100 σ σ' ∧ ∃ G : ℕ → List (Fact ℕ A),
      (∀ k ∈ positions4, σ'.running (p k) = some (addMem (G k) (y k))) ∧
      (∀ q ∈ Q, Fact.got s q.1 (pay q.1 q.2) ∈ G q.2) ∧
      (∀ k ∈ positions4, ∀ z ∈ G k, (∃ j, (j, k) ∈ Q ∧ z = .got s j (pay j k)) ∨
        ∃ l, (k, l) ∈ Q ∧ z = .sent s l (pay k l)) ∧
      (∀ pid, (∀ j ∈ positions4, pid ≠ p j) → σ'.running pid = σ.running pid) ∧ σ'.sigs = σ.sigs ∧
      σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧ (c.NoLuck σ → c.NoLuck σ') := by
  let jobs : List (Job ℕ A) := Q.map fun q => ⟨p q.1, p q.2, s, q.1, q.2, pay q.1 q.2⟩
  have hok : ∀ jb ∈ jobs, JobOk c σ jb := by
    intro jb hjb
    obtain ⟨⟨j, k⟩, hq, rfl⟩ := List.mem_map.1 hjb
    obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 (hQ4 _ hq)
    exact ⟨fun e => hjk (hinj j hj k hk e), hjk, ⟨y j, hrun j hj, hlive j hj, hmade _ hq, hsent _ hq, hgreet _ hq,
      hparty j hj⟩, ⟨y k, hrun k hk, hlive k hk, hparty k hk, hfirst _ hq⟩, ⟨hlife j hj, hlife k hk⟩, hstmt j k,
      hdeal j k⟩
  have hn1 : (jobs.map fun jb => (jb.spid, jb.s, jb.l, jb.pay)).Nodup := by
    simp only [jobs, List.map_map, Function.comp_def]
    refine List.Nodup.map_on (fun q hq q' hq' e => ?_) hQ
    simp only [Prod.mk.injEq] at e
    obtain ⟨hj, hk, -⟩ := mem_pairs4.1 (hQ4 _ hq)
    obtain ⟨hj', hk', -⟩ := mem_pairs4.1 (hQ4 _ hq')
    exact Prod.ext (hinj _ hj _ hj' e.1) e.2.2.1
  have hn2 : (jobs.map fun jb => (jb.rpid, jb.s, jb.j, jb.pay.name)).Nodup := by
    simp only [jobs, List.map_map, Function.comp_def]
    refine List.Nodup.map_on (fun q hq q' hq' e => ?_) hQ
    simp only [Prod.mk.injEq] at e
    obtain ⟨hj, hk, -⟩ := mem_pairs4.1 (hQ4 _ hq)
    obtain ⟨hj', hk', -⟩ := mem_pairs4.1 (hQ4 _ hq')
    exact Prod.ext e.2.2.1 (hinj _ hk _ hk' e.1)
  obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ := deliver_all (c := c) jobs σ hok hn1 hn2
  have len := (List.subperm_of_subset hQ hQ4).length_le
  refine ⟨σ', h1.mono (by simp only [jobs, List.length_map, pairs4_length] at len ⊢; omega), fun k => jobs.reverse.flatMap (·.adds (p k)), fun k hk => ?_, fun q hq => ?_,
    fun k hk z hz => ?_, fun pid hpid => ?_, h3, h4, h5, h6⟩
  · rw [h2, hrun k hk]; rfl
  · refine List.mem_flatMap.2 ⟨⟨p q.1, p q.2, s, q.1, q.2, pay q.1 q.2⟩, List.mem_reverse.2 (List.mem_map.2 ⟨q, hq, rfl⟩),
      ?_⟩
    simp [Job.adds]
  · obtain ⟨jb, hjb, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨⟨j, l⟩, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hjb)
    obtain ⟨hj, hl, -⟩ := mem_pairs4.1 (hQ4 _ hq)
    rcases adds_cases hz with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · have := hinj _ hl _ hk e
      subst this
      exact .inl ⟨j, hq, rfl⟩
    · have := hinj _ hj _ hk e
      subst this
      exact .inr ⟨l, hq, rfl⟩
  · rw [h2]
    have : jobs.reverse.flatMap (·.adds pid) = [] := by
      refine List.flatMap_eq_nil_iff.2 fun jb hjb => ?_
      obtain ⟨⟨j, l⟩, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hjb)
      obtain ⟨hj, hl, -⟩ := mem_pairs4.1 (hQ4 _ hq)
      simp [Job.adds, Ne.symm (hpid j hj), Ne.symm (hpid l hl)]
    rw [this]
    cases σ.running pid <;> simp [addMem]
end
section
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ}
section Stages
variable {σ0 : State ℕ A} {s : Sid ℕ A} {pids : ℕ → ℕ} {xs : ℕ → Proc ℕ A} {sh : ℕ → Share A}
theorem deal_round (hS : Setting c σ0 s pids xs sh) (v : A) (hv : v = 0) {σ : State ℕ A}
    (hrun : ∀ k < 4, σ.running (pids k) = some (helloProc s xs sh k)) :
    ∃ σ', Upto c Faults.none 100 σ σ' ∧ (∀ j ∈ positions4, σ'.running (pids (j - 1)) = some (dealtProc c s xs sh v j)) ∧
      (∀ pid, (∀ j ∈ positions4, pid ≠ pids (j - 1)) → σ'.running pid = σ.running pid) ∧ σ'.sigs = σ.sigs ∧
      σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧ (c.NoLuck σ → c.NoLuck σ') := by
  have hinj : ∀ j ∈ positions4, ∀ k ∈ positions4, pids (j - 1) = pids (k - 1) → j = k := by
    intro j hj k hk e
    simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hj hk
    have := hS.inj (j - 1) (by omega) (k - 1) (by omega) e
    omega
  have hrun' : ∀ j ∈ positions4, σ.running (pids (j - 1)) = some (helloProc s xs sh (j - 1)) := by
    intro j hj
    simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hj
    exact hrun (j - 1) (by omega)
  have hact : ∀ j ∈ positions4, c.act Faults.none (c.auth σ) (helloProc s xs sh (j - 1)) (.deal (.deal s 1 (constKeys s v) (nOf j))) =
      some { facts := dealFacts c s j (nOf j) (constKeys s v) (sh (j - 1)) } := by
    intro j hj
    have hj' : j ∈ [1, 2, 3, 4] := hj
    have hk : j - 1 < 4 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'; omega
    have hlive := live_helloProc hS hk
    rw [show j - 1 + 1 = j by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'; omega] at hlive
    refine act_deal hlive (dealtHd_helloProc hS hk 1) (by simp [constKeys]) (fun g' hg' => ?_) (four_nOk hS.four hj')
    simp only [constKeys, List.mem_replicate] at hg'
    rw [hg'.2]
    simp
  obtain ⟨σ', h1, h2, h3, h4, h5, h6, h7⟩ := members_act (c := c) (p := fun j => pids (j - 1))
    (x := fun j => helloProc s xs sh (j - 1)) hinj hrun' _ _ hact (fun _ _ => rfl) (fun _ _ => by rw [hv]; rfl)
  refine ⟨σ', h1, h2, h3, h4, h5, h6, fun hL => h7 hL fun j hj y hy => ?_⟩
  simp only [dealFacts, List.mem_append, List.mem_cons, List.mem_map, List.mem_filter] at hy
  rcases hy with ((rfl | rfl | rfl | rfl | h) | ⟨l, -, rfl⟩) <;> first | rfl | simp at h
end Stages
section Stages2
variable {σ0 : State ℕ A} {s : Sid ℕ A} {pids : ℕ → ℕ} {xs : ℕ → Proc ℕ A} {sh : ℕ → Share A}
theorem deliverDeals_round (hS : Setting c σ0 s pids xs sh) (v : A) {σ : State ℕ A}
    (hrun : ∀ j ∈ positions4, σ.running (pids (j - 1)) = some (dealtProc c s xs sh v j)) :
    ∃ σ', Upto c Faults.none 100 σ σ' ∧
      (∀ j ∈ positions4, σ'.running (pids (j - 1)) =
        some (addMem ((dealJobs c s pids sh v).reverse.flatMap (·.adds (pids (j - 1)))) (dealtProc c s xs sh v j))) ∧
      (∀ pid, (∀ j ∈ positions4, pid ≠ pids (j - 1)) → σ'.running pid = σ.running pid) ∧ σ'.sigs = σ.sigs ∧
      σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧ (c.NoLuck σ → c.NoLuck σ') := by
  obtain ⟨hn, hf, hm⟩ := hS.four
  have hp : ∀ l, s.party l = (⟨[0, 1, 2, 3], 1, 3⟩ : Committee ℕ).party l := fun l => by rw [Sid.party, hS.committee]
  have hinj : ∀ j ∈ positions4, ∀ k ∈ positions4, pids (j - 1) = pids (k - 1) → j = k := by
    intro j hj k hk e
    simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hj hk
    have := hS.inj (j - 1) (by omega) (k - 1) (by omega) e
    omega
  have hok : ∀ jb ∈ dealJobs c s pids sh v, DJobOk c σ jb := by
    intro jb hjb
    obtain ⟨⟨j, l⟩, hq, rfl⟩ := List.mem_map.1 hjb
    obtain ⟨hj, hl, hjl⟩ := mem_pairs4.1 hq
    have hj' : j - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hj; omega
    have hl' : l - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
    have hj1 : j - 1 + 1 = j := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hj; omega
    have hl1 : l - 1 + 1 = l := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
    have hnotj : ∀ ys : List (Fact ℕ A), (∀ y ∈ ys, ∀ s' j' sh', y ≠ .joined s' j' sh') →
        ∀ x, c.live (addMem ys x) s = c.live x s := fun ys hys x => live_addMem (c := c) hys x s
    have hdj : ∀ j' (y : Fact ℕ A), y ∈ dealFacts c s j' (nOf j') (constKeys s v) (sh (j' - 1)) →
        ∀ s' i sh', y ≠ .joined s' i sh' := by
      intro j' y hy s' i sh' e
      subst e
      simp [dealFacts] at hy
    have hlive : ∀ k ∈ positions4, c.live (dealtProc c s xs sh v k) s = some (k, sh (k - 1)) := by
      intro k hk
      have hk' : k - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
      have hk1 : k - 1 + 1 = k := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
      unfold dealtProc
      rw [hnotj _ (hdj k) _, live_helloProc hS hk', hk1]
    have hparty : ∀ k ∈ positions4, s.party k = some (dealtProc c s xs sh v k).party := by
      intro k hk
      have hk' : k - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
      have : (dealtProc c s xs sh v k).party = k - 1 := by
        simp [dealtProc, helloProc, addMem, joinedProc, hS.party _ hk']
      rw [this, hp]
      simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> rfl
    have hlife : ∀ k ∈ positions4, ∃ w, s.life k = some w := by
      intro k hk
      have hk' : k - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
      have hk1 : k - 1 + 1 = k := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
      exact ⟨_, hk1 ▸ hS.life _ hk'⟩
    refine ⟨fun e => hjl (hinj j hj l hl e), hjl, ⟨dealtProc c s xs sh v j, hrun j hj, ⟨sh (j - 1), hlive j hj⟩,
      made_dealtProc hS v hj hl hjl, sent_dealtProc hS v hj l _, by rw [frames_dealtProc hS v hj hl (Ne.symm hjl)]; simp,
      hparty j hj⟩, ⟨dealtProc c s xs sh v l, hrun l hl, ⟨sh (l - 1), hlive l hl⟩, hparty l hl, ?_,
      firstHd_dealtProc hS v hl hjl _⟩, hlife j hj, hlife l hl⟩
    simp [Proc.frame, frames_dealtProc hS v hl hj hjl, DJob.pay, Pay.name]
  have hn1 : ((dealJobs c s pids sh v).map fun jb => (jb.spid, jb.s, jb.l, jb.pay)).Nodup := by
    simp only [dealJobs, List.map_map, Function.comp_def]
    refine List.Nodup.map_on (fun q hq q' hq' e => ?_) pairs4_nodup
    simp only [Prod.mk.injEq] at e
    obtain ⟨hj, hk, -⟩ := mem_pairs4.1 hq
    obtain ⟨hj', hk', -⟩ := mem_pairs4.1 hq'
    exact Prod.ext (hinj _ hj _ hj' e.1) e.2.2.1
  have hn2 : ((dealJobs c s pids sh v).map fun jb => (jb.rpid, jb.s, jb.j, jb.pay.name)).Nodup := by
    simp only [dealJobs, List.map_map, Function.comp_def]
    refine List.Nodup.map_on (fun q hq q' hq' e => ?_) pairs4_nodup
    simp only [Prod.mk.injEq] at e
    obtain ⟨hj, hk, -⟩ := mem_pairs4.1 hq
    obtain ⟨hj', hk', -⟩ := mem_pairs4.1 hq'
    exact Prod.ext e.2.2.1 (hinj _ hk _ hk' e.1)
  obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ := deliver_deals (c := c) _ σ hok hn1 hn2
  refine ⟨σ', h1.mono (by simp [dealJobs, pairs4_length]), fun j hj => by rw [h2, hrun j hj]; rfl, fun pid hpid => ?_, h3, h4, h5, h6⟩
  rw [h2]
  have : (dealJobs c s pids sh v).reverse.flatMap (·.adds pid) = [] := by
    refine List.flatMap_eq_nil_iff.2 fun jb hjb => ?_
    obtain ⟨⟨j, l⟩, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hjb)
    obtain ⟨hj, hl, -⟩ := mem_pairs4.1 hq
    simp [DJob.adds, Ne.symm (hpid j hj), Ne.symm (hpid l hl)]
  rw [this]
  cases σ.running pid <;> simp [addMem]
end Stages2
end
section
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {σ0 : State ℕ A} {s : Sid ℕ A} {pids : ℕ → ℕ} {xs : ℕ → Proc ℕ A} {sh : ℕ → Share A}
theorem state_all (hS : Setting c σ0 s pids xs sh) (v : A) {σ : State ℕ A}
    (hrun : ∀ l ∈ positions4, σ.running (pids (l - 1)) = some (procE c s pids xs sh v 3 l)) :
    ∃ (st : ℕ → Stmt ℕ A) (σ' : State ℕ A), Upto c Faults.none 100 σ σ' ∧ (∀ l ∈ positions4, StmtGood c s sh v l (st l)) ∧
      (∀ l ∈ positions4, σ'.running (pids (l - 1)) = some (procF c s pids xs sh v l (st l))) ∧
      (∀ pid, (∀ j ∈ positions4, pid ≠ pids (j - 1)) → σ'.running pid = σ.running pid) ∧
      (∀ l ∈ positions4, ∃ y ∈ σ'.sigs, y.p = l - 1 ∧ y.x = .stmt (st l)) ∧ σ'.procs.length = σ.procs.length ∧
      σ.net <+: σ'.net ∧ (c.NoLuck σ → c.NoLuck σ') ∧ (∀ y ∈ σ.sigs, y ∈ σ'.sigs) ∧
      ∀ y ∈ σ'.sigs, y ∈ σ.sigs ∨ ∃ st', y.x = .stmt st' := by
  have hne : ∀ j ∈ positions4, ∀ k ∈ positions4, j ≠ k → pids (j - 1) ≠ pids (k - 1) := by
    intro j hj k hk hjk e
    simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hj hk
    have := hS.inj (j - 1) (by omega) (k - 1) (by omega) e
    omega
  have m1 : (1 : ℕ) ∈ positions4 := by decide
  have m2 : (2 : ℕ) ∈ positions4 := by decide
  have m3 : (3 : ℕ) ∈ positions4 := by decide
  have m4 : (4 : ℕ) ∈ positions4 := by decide
  obtain ⟨st1, σ1, g1, s1, r1, o1, sg1, l1, n1, L1⟩ := state_one hS v m1 (hrun 1 m1)
  obtain ⟨st2, σ2, g2, s2, r2, o2, sg2, l2, n2, L2⟩ := state_one hS v m2
    (by rw [o1 _ (hne 2 m2 1 m1 (by decide))]; exact hrun 2 m2)
  obtain ⟨st3, σ3, g3, s3, r3, o3, sg3, l3, n3, L3⟩ := state_one hS v m3
    (by rw [o2 _ (hne 3 m3 2 m2 (by decide)), o1 _ (hne 3 m3 1 m1 (by decide))]; exact hrun 3 m3)
  obtain ⟨st4, σ4, g4, s4, r4, o4, sg4, l4, n4, L4⟩ := state_one hS v m4
    (by rw [o3 _ (hne 4 m4 3 m3 (by decide)), o2 _ (hne 4 m4 2 m2 (by decide)), o1 _ (hne 4 m4 1 m1 (by decide))]
        exact hrun 4 m4)
  refine ⟨fun l => if l = 1 then st1 else if l = 2 then st2 else if l = 3 then st3 else st4, σ4,
    ((((Upto.act s1).trans (Upto.act s2)).trans (Upto.act s3)).trans (Upto.act s4)).mono, ?_, ?_, ?_, ?_,
    by rw [l4, l3, l2, l1], n1.trans (n2.trans (n3.trans n4)), L4 ∘ L3 ∘ L2 ∘ L1,
    fun y hy => by rw [sg4, sg3, sg2, sg1]; simp [hy], fun y hy => by
      rw [sg4, sg3, sg2, sg1] at hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | rfl | rfl | hy
      exacts [.inr ⟨_, rfl⟩, .inr ⟨_, rfl⟩, .inr ⟨_, rfl⟩, .inr ⟨_, rfl⟩, .inl hy]⟩
  · intro l hl
    simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simpa
  · intro l hl
    simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · simp only [if_pos]
      rw [o4 _ (hne 1 m1 4 m4 (by decide)), o3 _ (hne 1 m1 3 m3 (by decide)), o2 _ (hne 1 m1 2 m2 (by decide)), r1]
    · simp only [if_neg (by decide : (2 : ℕ) ≠ 1), if_pos]
      rw [o4 _ (hne 2 m2 4 m4 (by decide)), o3 _ (hne 2 m2 3 m3 (by decide)), r2]
    · simp only [if_neg (by decide : (3 : ℕ) ≠ 1), if_neg (by decide : (3 : ℕ) ≠ 2), if_pos]
      rw [o4 _ (hne 3 m3 4 m4 (by decide)), r3]
    · simp only [if_neg (by decide : (4 : ℕ) ≠ 1), if_neg (by decide : (4 : ℕ) ≠ 2), if_neg (by decide : (4 : ℕ) ≠ 3)]
      exact r4
  · intro pid hpid
    rw [o4 _ (hpid 4 m4), o3 _ (hpid 3 m3), o2 _ (hpid 2 m2), o1 _ (hpid 1 m1)]
  · intro l hl
    simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨⟨pids (1 - 1), 1 - 1, .stmt st1⟩, by rw [sg4, sg3, sg2, sg1]; simp, rfl, by simp⟩
    · exact ⟨⟨pids (2 - 1), 2 - 1, .stmt st2⟩, by rw [sg4, sg3, sg2]; simp, rfl, by simp⟩
    · exact ⟨⟨pids (3 - 1), 3 - 1, .stmt st3⟩, by rw [sg4, sg3]; simp, rfl, by simp⟩
    · exact ⟨⟨pids (4 - 1), 4 - 1, .stmt st4⟩, by rw [sg4]; simp, rfl, by simp⟩
end
section
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ}
theorem seq4 {n : ℕ} {σ : State ℕ A} {p : ℕ → ℕ} {y y' : ℕ → Proc ℕ A}
    (hinj : ∀ j ∈ positions4, ∀ k ∈ positions4, p j = p k → j = k) (hrun : ∀ j ∈ positions4, σ.running (p j) = some (y j))
    (h : ∀ j ∈ positions4, ∀ τ : State ℕ A, τ.running (p j) = some (y j) → τ.sigs = σ.sigs → ∃ τ',
      Upto c Faults.none n τ τ' ∧ τ'.running (p j) = some (y' j) ∧
      (∀ pid, pid ≠ p j → τ'.running pid = τ.running pid) ∧ τ'.sigs = τ.sigs ∧ τ'.procs.length = τ.procs.length ∧
      τ.net <+: τ'.net ∧ (c.NoLuck τ → c.NoLuck τ')) :
    ∃ σ', Upto c Faults.none (4 * n) σ σ' ∧ (∀ j ∈ positions4, σ'.running (p j) = some (y' j)) ∧
      (∀ pid, (∀ j ∈ positions4, pid ≠ p j) → σ'.running pid = σ.running pid) ∧ σ'.sigs = σ.sigs ∧
      σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧ (c.NoLuck σ → c.NoLuck σ') := by
  have hne : ∀ j ∈ positions4, ∀ k ∈ positions4, j ≠ k → p j ≠ p k := fun j hj k hk hjk e => hjk (hinj j hj k hk e)
  have m1 : (1 : ℕ) ∈ positions4 := by decide
  have m2 : (2 : ℕ) ∈ positions4 := by decide
  have m3 : (3 : ℕ) ∈ positions4 := by decide
  have m4 : (4 : ℕ) ∈ positions4 := by decide
  obtain ⟨σ1, s1, r1, o1, g1, l1, n1, L1⟩ := h 1 m1 σ (hrun 1 m1) rfl
  obtain ⟨σ2, s2, r2, o2, g2, l2, n2, L2⟩ := h 2 m2 σ1 (by rw [o1 _ (hne 2 m2 1 m1 (by decide))]; exact hrun 2 m2) g1
  obtain ⟨σ3, s3, r3, o3, g3, l3, n3, L3⟩ := h 3 m3 σ2
    (by rw [o2 _ (hne 3 m3 2 m2 (by decide)), o1 _ (hne 3 m3 1 m1 (by decide))]; exact hrun 3 m3) (g2.trans g1)
  obtain ⟨σ4, s4, r4, o4, g4, l4, n4, L4⟩ := h 4 m4 σ3
    (by rw [o3 _ (hne 4 m4 3 m3 (by decide)), o2 _ (hne 4 m4 2 m2 (by decide)), o1 _ (hne 4 m4 1 m1 (by decide))]
        exact hrun 4 m4) (g3.trans (g2.trans g1))
  refine ⟨σ4, (((s1.trans s2).trans s3).trans s4).mono, fun l hl => ?_, fun pid hpid => ?_, by rw [g4, g3, g2, g1],
    by rw [l4, l3, l2, l1], n1.trans (n2.trans (n3.trans n4)), L4 ∘ L3 ∘ L2 ∘ L1⟩
  · simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · rw [o4 _ (hne 1 m1 4 m4 (by decide)), o3 _ (hne 1 m1 3 m3 (by decide)), o2 _ (hne 1 m1 2 m2 (by decide)), r1]
    · rw [o4 _ (hne 2 m2 4 m4 (by decide)), o3 _ (hne 2 m2 3 m3 (by decide)), r2]
    · rw [o4 _ (hne 3 m3 4 m4 (by decide)), r3]
    · exact r4
  · rw [o4 _ (hpid 4 m4), o3 _ (hpid 3 m3), o2 _ (hpid 2 m2), o1 _ (hpid 1 m1)]
theorem read_all {σ : State ℕ A} {p : ℕ → ℕ} {y : ℕ → Proc ℕ A} (w : ℕ) (e : Entry ℕ A)
    (hinj : ∀ j ∈ positions4, ∀ k ∈ positions4, p j = p k → j = k) (hrun : ∀ j ∈ positions4, σ.running (p j) = some (y j))
    (hv : ∀ j ∈ positions4, c.valid Faults.none (c.auth σ) w ((y j).logs w) e = true) :
    ∃ σ', Upto c Faults.none 4 σ σ' ∧ (∀ j ∈ positions4, σ'.running (p j) = some (readProc (y j) w e)) ∧
      (∀ pid, (∀ j ∈ positions4, pid ≠ p j) → σ'.running pid = σ.running pid) ∧ σ'.sigs = σ.sigs ∧
      σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧ (c.NoLuck σ → c.NoLuck σ') := by
  refine seq4 (n := 1) hinj hrun fun j hj τ hx hs => ?_
  have hau : c.auth τ = c.auth σ := by
    funext q b
    unfold Ctx.auth
    rw [hs]
  have hup : (y j).up = true := by
    simp only [State.running, Option.filter_eq_some_iff] at hx
    exact hx.2
  have h1 := step_read (c := c) hx (by rw [hau]; exact hv j hj)
  exact ⟨{ τ with procs := τ.procs.set (p j) (readProc (y j) w e) }, Upto.act h1, running_set_self hx hup,
    fun pid h => running_set_other h, rfl, by simp, List.prefix_refl _, noLuck_read hx⟩
theorem decide_round {σ : State ℕ A} {p : ℕ → ℕ} {y : ℕ → Proc ℕ A} (s : Sid ℕ A) (kd : Dec) (e : Entry ℕ A)
    (hinj : ∀ j ∈ positions4, ∀ k ∈ positions4, p j = p k → j = k) (hrun : ∀ j ∈ positions4, σ.running (p j) = some (y j))
    (hm : s.members = [1, 2, 3, 4]) (ht : s.t ≤ 4)
    (hlive : ∀ j ∈ positions4, ∃ sh, c.live (y j) s = some (j, sh)) (hparty : ∀ j ∈ positions4, s.party j = some (y j).party)
    (hlife : ∀ j ∈ positions4, ∃ v, s.life j = some v) (hlog : ∀ j ∈ positions4, ((y j).lg s).decision s kd = some e)
    (hmsg : ∀ s' j' m, e ≠ .msg s' j' m)
    (hnone : ∀ j ∈ positions4, ∀ e', Fact.echoed e' ∈ (y j).mem → e'.dec ≠ some (s, kd))
    (hsent : ∀ q ∈ pairs4, (y q.1).has (.sent s q.2 (.echo e)) = false)
    (hgreet : ∀ q ∈ pairs4, (y q.1).frames s q.2 ≠ [])
    (hfirst : ∀ q ∈ pairs4, (y q.2).frame s q.1 (Pay.echo e).name = none)
    (hheld : ∀ j ∈ positions4, (y j).heldDec s kd = none)
    (hluck : ∀ s' b sts, e = .deal s' b sts → ∀ d ∈ Ctx.counted Faults.none s' b sts, ¬ c.Lucky s' d.1 d.2) :
    ∃ σ', Upto c Faults.none 1000 σ σ' ∧ ∃ G : ℕ → List (Fact ℕ A),
      (∀ j ∈ positions4, σ'.running (p j) = some (addMem (.held e :: (G j ++ echoFacts s j e)) (y j))) ∧
      (∀ j ∈ positions4, ∀ z ∈ G j, (∃ i, z = .got s i (.echo e)) ∨ ∃ l, z = .sent s l (.echo e)) ∧
      (∀ pid, (∀ j ∈ positions4, pid ≠ p j) → σ'.running pid = σ.running pid) ∧ σ'.sigs = σ.sigs ∧
      σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧ (c.NoLuck σ → c.NoLuck σ') := by
  have hej : ∀ j, ∀ z ∈ echoFacts s j e, z = .echoed e ∨ z = .got s j (.echo e) ∨ ∃ l, z = .made s l (.echo e) := by
    intro j z hz
    simp only [echoFacts, List.mem_cons, toAll, List.mem_map] at hz
    rcases hz with rfl | ⟨l, -, rfl⟩
    · exact .inl rfl
    · split
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨l, rfl⟩)
  have hnj : ∀ j, ∀ z ∈ echoFacts s j e, ∀ s' i sh, z ≠ .joined s' i sh := by
    intro j z hz s' i sh h
    rcases hej j z hz with rfl | rfl | ⟨_, rfl⟩ <;> cases h
  obtain ⟨σ1, h1, r1, o1, g1, l1, n1, L1⟩ := seq4 (n := 1) (c := c) (y' := fun j => addMem (echoFacts s j e) (y j)) hinj hrun
    fun j hj τ hx _ => by
      obtain ⟨τ', a, b, d⟩ := echo_one (c := c) hx (hlive j hj) (hlog j hj) hmsg (hnone j hj) hluck
      exact ⟨τ', Upto.act a, b, d⟩
  obtain ⟨σ2, h2, G, r2, gG, cG, o2, g2, l2, n2, L2⟩ := members_deliver (c := c) (y := fun j => addMem (echoFacts s j e) (y j))
    s (fun _ _ => .echo e) hinj r1
    (fun j hj => by obtain ⟨sh, h⟩ := hlive j hj; exact ⟨sh, by rw [live_addMem (hnj j)]; exact h⟩) hparty hlife
    (fun q hq => by
      obtain ⟨-, hk, hjk⟩ := mem_pairs4.1 hq
      rw [has_addMem, Bool.or_eq_true, decide_eq_true_eq]
      left
      simp only [echoFacts, List.mem_cons, toAll, List.mem_map, hm]
      exact .inr ⟨q.2, by simpa [positions4] using hk, by rw [if_neg (Ne.symm hjk)]⟩)
    (fun q hq => by
      rw [has_addMem, hsent q hq, Bool.or_false, decide_eq_false_iff_not]
      intro h
      rcases hej _ _ h with h | h | ⟨_, h⟩ <;> cases h)
    (fun q hq => by
      rw [frames_addMem]
      intro h
      exact hgreet q hq (List.append_eq_nil_iff.1 h).2)
    (fun q hq => by
      obtain ⟨-, -, hjk⟩ := mem_pairs4.1 hq
      refine frame_addMem_none (hfirst q hq) fun pay hp => ?_
      rcases hej _ _ hp with h | h | ⟨_, h⟩
      · cases h
      · exact absurd (Fact.got.inj h).2.1 hjk
      · cases h)
    (fun _ _ _ h => by cases h) (fun _ _ => rfl)
  have cG' : ∀ j ∈ positions4, ∀ z ∈ G j, (∃ i, z = .got s i (.echo e)) ∨ ∃ l, z = .sent s l (.echo e) := by
    intro j hj z hz
    rcases cG j hj z hz with ⟨i, -, h⟩ | ⟨l, -, h⟩
    · exact .inl ⟨i, h⟩
    · exact .inr ⟨l, h⟩
  obtain ⟨σ3, h3, r3, o3, g3, l3, n3, L3⟩ := members_act (c := c)
    (x := fun j => addMem (G j) (addMem (echoFacts s j e) (y j))) hinj r2 (fun _ => .hold s kd)
    (fun _ => { facts := [.held e] }) (fun j hj => by
      obtain ⟨sh, h⟩ := hlive j hj
      refine act_hold (j := j) (sh := sh) ?_ (hlog j hj) ?_ ?_ ?_
      · rw [live_addMem (fun z hz s' i sh' h => by rcases cG' j hj z hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h),
          live_addMem (hnj j)]
        exact h
      · simp [has_addMem, echoFacts]
      · simp only [Proc.heldDec, addMem, List.findSome?_append]
        rw [List.findSome?_eq_none_iff.2 (fun z hz => by rcases cG' j hj z hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl),
          List.findSome?_eq_none_iff.2 (fun z hz => by rcases hej j z hz with rfl | rfl | ⟨_, rfl⟩ <;> rfl)]
        simpa [Proc.heldDec] using hheld j hj
      · rw [List.filter_eq_self.2, hm]
        · simpa using ht
        · intro i hi
          rw [hm] at hi
          rw [has_addMem, has_addMem]
          by_cases e1 : i = j
          · have : Fact.got s i (.echo e) ∈ echoFacts s j e := by
              simp only [echoFacts, List.mem_cons, toAll, List.mem_map, hm]
              exact .inr ⟨j, by simpa [e1] using hi, by simp [e1]⟩
            simp [this]
          · have := gG (i, j) (mem_pairs4.2 ⟨hi, hj, e1⟩)
            simp [this])
    (fun _ _ => rfl)
  refine ⟨σ3, ((h1.trans h2).trans h3).mono, G, fun j hj => ?_, cG', fun pid hpid => ?_, by rw [g3, g2, g1],
    by rw [l3, l2, l1], n1.trans (n2.trans n3), fun hL => L3 (L2 (L1 hL)) fun j hj z hz => ?_⟩
  · rw [r3 j hj]
    simp [addMem]
  · rw [o3 pid hpid, o2 pid hpid, o1 pid hpid]
  · rw [List.mem_singleton.1 hz]
    rfl
end
end JoinRun.Kg
end Gyre.Async
