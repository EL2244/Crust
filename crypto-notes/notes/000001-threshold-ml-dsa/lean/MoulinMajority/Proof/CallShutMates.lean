import MoulinMajority.Proof.CallShutAll
import MoulinMajority.Proof.CallWireBare
import MoulinMajority.Proof.CallWireRun
import MoulinMajority.Proof.LinkPureFresh
noncomputable section
namespace MoulinMajority.ByteBlame.Road.Cells
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.Byte
open Moulin.Engine (nth)
variable {G : Setup} {g : Fix'} {k : Kit G} {s : Wires G} {σ : Mach G} {l l' : Link G}

theorem snap_of (I : Keep.Inv k g s σ) (m : l ∈ s.links) (o : l.isOpen) (n : 1 ≤ l.n) : Snap σ l := by
  have := (I.2 l m).2
  rcases e : l.runBelow with c | c <;> rw [e] at this
  · obtain ⟨a, -, -, -, -, h, -⟩ := this.2.2 o; exact (h n).1
  · obtain ⟨a, -, -, h, -⟩ := this; exact h
theorem first_of (F : Firm k g s σ) (h : Snap σ l) : ∃ y r, Keep.Ready g s σ y r ∧ y.party = l.party ∧ Turn y.task l ∧ y.seeds = l.seeds ∧
    y.sid = l.sid ∧ y.keys = l.keys ∧ y.runs = l.runs := by
  obtain ⟨y, my, -, e, a, b, c, -, tn⟩ := h
  obtain ⟨-, -, ⟨r, -, R⟩, -⟩ := F.firsts.1 y my
  exact ⟨y.2.2, r, R, congrArg (·.party) e, tn, congrArg (·.seeds) e, a, b, c⟩
theorem armed_of (F : Firm k g s (view σ)) (h : Snap (view σ) l) : Armed (sh σ) l := by
  obtain ⟨y, r, R, e1, e2, e3, -, e5, e6⟩ := first_of F h
  have M := Pure.made_stat F R.origin
  refine ⟨fun c m => F.names.2 c (M.seeds.2.1 (e3 ▸ m)), fun _ => ⟨fun j p => ?_, fun j m c => h.hidden F m c⟩⟩
  replace p : j ∈ y.task.partners y.party := by
    rw [e1]; rcases e2 with e | ⟨-, e, ok, -⟩
    exacts [e ▸ p, after_partners (e ▸ ok) (e ▸ p)]
  have := R.keys.2 j (Keep.partners_sub M.ok p); unfold runOf at this; rw [if_pos p, e6] at this; split_ifs at this
  exacts [let ⟨_, v⟩ := this.2 p; (List.getElem?_eq_some_iff.1 v).1,
    let ⟨_, _, _, _, w⟩ := this; let ⟨_, v, _⟩ := w p; (List.getElem?_eq_some_iff.1 v).1]
theorem mates_ready (ok : k.Ok) (F : Firm k g s σ) (ne : ¬ Excused σ) {r r'} (h : Keep.Ready g s σ l r) (R : Keep.Ready g s σ l' r')
    (b : Batch l.task) (rid : l.sid = l'.sid) (n : l.party ≠ l'.party) : (∃ c, pairOf (sh σ) l l'.party = some c ∧ pairOf (sh σ) l' l.party = some c) ∧
    (l'.party ∈ l.task.partners l.party → (sh σ).names[l.runs l'.party]? = (sh σ).names[l'.runs l.party]?) := by
  have M := Pure.made_stat F h.origin; have M' := Pure.made_stat F R.origin
  obtain ⟨t, -, I⟩ := Pure.ready_rid F ne h R rid
  have m : l'.party ∈ others l := (Pure.mem_others M.ok).2 ⟨t ▸ (mem_sdiff.1 M'.seat).1, n.symm⟩
  have m' : l.party ∈ others l' := Pure.other_symm M t.symm m
  have p : Placed l l'.party := ⟨(mem_sdiff.1 M'.seat).2, fun a => (Pure.target_mem M.ok (h.keys.1 a)).2.2.2 b.2⟩
  have p' : Placed l' l.party := ⟨(mem_sdiff.1 M.seat).2, fun a => (Pure.target_mem M'.ok (R.keys.1 a)).2.2.2 (t ▸ b.2)⟩
  have e1 := Pure.mutual_pair ok F ne h R I m p p'
  obtain ⟨c, v, -, -, w⟩ := (if_neg p.1).mp (h.keys.2 _ m)
  obtain ⟨c', v', -, -, w'⟩ := (if_neg p'.1).mp (R.keys.2 _ m')
  refine ⟨⟨_, v, e1 ▸ v⟩, fun u => ?_⟩
  have u' : l.party ∈ l'.task.partners l'.party := t ▸ (Pure.partner_symm M.ok (mem_sdiff.1 M.seat).1 m).1 u
  obtain ⟨a, w1, w2⟩ := w u; obtain ⟨a', w1', w2'⟩ := w' u'
  have nu : l.task.number l.party ≠ l.task.number l'.party := fun u => n
    (Pure.number_inj ok.1 M.ok (mem_sdiff.1 M.seat).1 ((Pure.mem_others M.ok).1 m).1 u)
  have en : l'.ends l.party = l.ends l'.party := by unfold Link.ends; rw [← t]; split_ifs <;> first | omega | rfl
  rw [v, v'] at e1; cases e1
  unfold runOf at w1 w1'; rw [if_pos u] at w1; rw [if_pos u'] at w1'
  rw [w1, w1', show a = a' from ((F.names.1 _ w2).2.2 _ w2').1 (by rw [en, ← t, rid])]
theorem _root_.MoulinMajority.ByteBlame.Road.mates : Mates := fun G k g ok _ z l l' gd m m' o o' b n n' _ rid ne => by
  obtain ⟨y, r, R, e1, e2, -, e4, e5, e6⟩ := first_of gd.1.1 (snap_of gd.1 m o n.ge)
  obtain ⟨y', r', R', f1, -, -, f4, f5, f6⟩ := first_of gd.1.1 (snap_of gd.1 m' o' n'.ge)
  replace e2 : y.task = l.task := by
    refine (e2.resolve_right fun u => ?_).symm
    have r := (gd.1.2 l m).2
    rcases e : l.runBelow with c | c <;> rw [e] at r u
    · cases u.2.2.2.2
    · obtain ⟨_, -, -, -, -, -, v, -⟩ := r; have := Pure.passAt_pos (t := l.task); omega
  have := mates_ready ok gd.1.1 gd.2.1 R R' (e2 ▸ b) (e4.trans (rid.symm.trans f4.symm)) (e1 ▸ f1 ▸ ne)
  unfold pairOf at this ⊢
  rwa [e1, e2, e5, e6, f1, f5, f6] at this
theorem _root_.MoulinMajority.ByteBlame.Road.asked : Asked := fun G k g ok L z gd => by
  refine ⟨fun o y z' ⟨y', σ₁, st, e, e'⟩ => ?_, fun w p y z' h => ?_, fun w p y z' nt h => ?_⟩
  · obtain ⟨a, b⟩ := vaulted G k g ok L _ _ _ _ st gd.2.2
    obtain ⟨rfl, e₂⟩ := Prod.mk.inj e
    exact ⟨Prod.ext e₂ (e'.trans a), b⟩
  · obtain ⟨y', σ₁, st, e, e'⟩ := h
    obtain ⟨a, b⟩ := vaulted G k g ok L _ _ _ _ st gd.2.2
    obtain ⟨rfl, e₂⟩ := Prod.mk.inj e
    exact ⟨Prod.ext e₂ (e'.trans a), congrArg (List.ofFn (n := 64)) b⟩
  · obtain ⟨y₁, σ₂, ⟨y', σ₁, st, h'⟩, e, e'⟩ := path_bind h
    obtain ⟨a, b⟩ := vaulted G k g ok L _ _ _ _ st gd.2.2
    dsimp only at h'
    split_ifs at h' with c
    · exact (nt c.1).elim
    obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨rfl, e₂⟩ := Prod.mk.inj e
    exact ⟨Prod.ext e₂ (e'.trans a), b⟩
theorem _root_.MoulinMajority.ByteBlame.Road.shown : Shown := fun G k g ok L c z y z' l e gd hl o b at' n lock h => by
  have m := List.mem_of_getElem? hl
  have arm := armed_of gd.1.1 (snap_of gd.1 m o n)
  have rides := (gd.1.2 l m).2
  rw [at'] at rides
  obtain ⟨a, ha, ⟨a1, -, a3, -, -, _, f, a4, -⟩, -⟩ := rides.2.2 o
  have tries : l.task.attempts ≠ 0 := by
    obtain ⟨ok', bt⟩ := b
    rcases ht : l.task with _ | ⟨S, key, K⟩ | _ <;> rw [ht] at bt ok' <;> cases bt
    have := ok'.2.2.2.1
    show K.attempts ≠ 0; omega
  suffices u : Tr k g (act k (.abort c)) z.1 z.2 fun y _ σ' => ∃ x x', List.Forall₂ (Shows (sh σ')) l.seeds x ∧
      List.Forall₂ (fun j => Shows (sh σ') (l.runs j)) (l.task.partners l.party) x' ∧ y = some (x ++ x').flatten from u _ _ _ h
  simp only [act]
  refine tr_get ?_
  simp only [hl]
  refine tr_need (fun n => (n o).elim) fun _ => tr_modify (tr_then (sure_down fun _ _ st => vaulted G k g ok L _ _ _ _ st gd.2.2)
    fun r σ' u => ?_)
  obtain ⟨said, mv, sh'⟩ := u e at' n arm
  unfold Keep.Moves at mv
  rw [stop_eq, Hop.fixed_pure, PMF.mem_support_pure_iff, show z.2.1.1.1.runs[e]? = some a from ha] at mv
  have := congrArg (·.1) mv
  dsimp only [Option.elim] at this
  rw [if_pos ⟨by rw [a4]; rfl, a1 ▸ tries, fun h => by rw [h] at a3; exact absurd a3 (by simp; omega), lock a ha⟩] at this
  obtain ⟨x, x', h1, h2, rfl⟩ := sh' (this ▸ rfl)
  exact tr_pure ⟨x, x', h1, h2, rfl⟩
end MoulinMajority.ByteBlame.Road.Cells
