import Graupel.Moves.Proof.RareSane
/-! # The stores do not depend on the secret hk of an honest machine -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare.Hk
open Classical Finset Common Common.Hop
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type}

section
variable (s : Seat L) (y : Key)
/-- An event, a mark, a store and the stores, with y in the place of the secret hk of s. -/
def reEvent : Event L CT → Event L CT | .used h k x true => .used h (if h = .hk s then y else k) x true | e => e
def reMark : Mark L CT → Mark L CT
  | .event e => .event (reEvent s y e) | .kept a k h r => .kept a (if a = s then y else k) h r | e => e
def reRing (c : Prop) (r : Ring kem) : Ring kem := { r with hk := y, held := if c then fun _ => y else r.held }
def reVault (v : Vault L kem) : Vault L kem := { v with
  ring := update v.ring s (reRing y (v.origin s = none ∧ s.1 ≠ 0) (v.ring s))
  start := update v.start s (reRing y (s.1 ≠ 0) (v.start s)), log := v.log.map (reEvent s y) }
def reSt (σ : St L kem) : St L kem := (reVault s y σ.1, σ.2.map (reMark s y))
end
variable {s a : Seat L} {y k : Key} {v : Vault L kem} {u : Under kem.CT} {x : PrfIn kem.CT} {g : Table L kem}
theorem re_label : (reVault s y v).label a u = v.label a u := by
  rcases u with _ | _ | _ | c | _ <;> try rfl
  simp only [Vault.label, reVault, List.findSome?_map]
  congr 1; funext e; rcases e with ⟨_, _, _, _ | _⟩ | _ | _ | _ <;> rfl
theorem re_shown (o : s ∉ v.fallen) : (reVault s y v).shown k x = v.shown k x := by
  simp only [Vault.shown, reVault, List.findSome?_map]
  congr 1; funext e; rcases e with ⟨h, _, _, _ | _⟩ | _ | _ | _ <;> try rfl
  by_cases z : h = .hk s
  · subst z; exact (if_neg fun i => i.2.2 ⟨o, o⟩).trans (if_neg fun i => i.2.2 ⟨o, o⟩).symm
  · simp only [comp, reEvent, z, if_false]; rfl
theorem re_peek (o : s ∉ v.fallen) : peek g (reVault s y v) a u k x = peek g v a u k x := by
  simp only [peek, aim, re_label, re_shown o]; rfl
theorem re_marks : marks (reVault s y v) a u k x = marks v a u k x := by simp only [marks, re_label]; rfl
theorem marks_re (n : v.label a u ≠ some (.hk s)) : (marks v a u k x).map (reEvent s y) = marks v a u k x := by
  refine (List.map_congr_left fun e m => ?_).trans (List.map_id _)
  rcases mem_marks m with ⟨rfl, -⟩ | ⟨h, z, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> try rfl
  exact congrArg (Event.used h · x true) (if_neg fun (i : h = .hk s) => n (i ▸ z))
/-- The names of pair keys of runs have their form. -/
def Linked (v : Vault L kem) : Prop := ∀ a r k h, v.link a r k = some h → ∃ tid lo hi b, h = .link tid lo hi a b ∨ h = .link tid lo hi b a
theorem label_hk (l : Linked v) (z : v.label a u = some (.hk s)) : a = s ∧ u = .hk := by
  rcases u with _ | j | _ | c | _
  · cases z; exact ⟨rfl, rfl⟩
  · simp only [Vault.label] at z; split at z <;> cases z
  · obtain ⟨_, -, z⟩ := Option.map_eq_some_iff.1 z; cases z
  · obtain ⟨_, _, z, -⟩ := got_spec z; cases z
  · obtain ⟨_, _, _, _, z | z⟩ := l _ _ _ _ z <;> cases z
theorem re_ring (n : a ≠ s) : (reVault s y v).ring a = v.ring a := update_of_ne n ..
theorem re_ring_self : (reVault s y v).ring s = reRing y (v.origin s = none ∧ s.1 ≠ 0) (v.ring s) := update_self ..
theorem re_sent : ((reVault s y v).ring a).sent = (v.ring a).sent := by
  by_cases n : a = s; exacts [by subst n; rw [re_ring_self]; rfl, by rw [re_ring n]]
theorem re_dk : ((reVault s y v).ring a).dk = (v.ring a).dk := by
  by_cases n : a = s; exacts [by subst n; rw [re_ring_self]; rfl, by rw [re_ring n]]
/-- A read at a place that holds no copy of hk. -/
theorem re_look (o : s ∉ v.fallen) (l : Linked v) (f : ∀ j, u = .held j → ¬ v.Stray a j) :
    look g (reVault s y v) a u x = look g v a u x ∧ trace (reVault s y v) a u x = (trace v a u x).map (reEvent s y) := by
  simp only [look, trace, re_peek o, re_marks]
  by_cases n : a = s ∧ u = .hk
  · obtain ⟨rfl, rfl⟩ := n
    have z : v.label a .hk = some (.hk a) := rfl
    refine ⟨by simp only [peek, aim_shut z ⟨o, o⟩]; rfl, ?_⟩
    simp only [marks, z, show v.Hidden (.hk a) from ⟨o, o⟩, if_true, re_ring_self]
    cases x <;> simp [reEvent, keyAt, reRing]
  have e : keyAt ((reVault s y v).ring a) u = keyAt (v.ring a) u := by
    by_cases n' : a = s
    · subst n'
      rw [re_ring_self]
      rcases u with _ | j | _ | _ | _ <;> try rfl
      · exact absurd ⟨rfl, rfl⟩ n
      · simp only [keyAt, reRing]; rw [if_neg fun i => f j rfl (by simp only [Vault.Stray, i.1]; exact i.2)]
    · rw [re_ring n']
  rw [e, marks_re fun z => n (label_hk l z)]
  exact ⟨rfl, rfl⟩
variable {F : Prims E L kem.CT} {l : List (Mark L kem.CT)} {ek : Seat L → kem.EK} {c : KeyCall L kem.CT}
theorem re_call (o : s ∉ v.fallen) (n : Linked v) (f : ¬ Odd l v a c) :
    said g .own (reVault s y v) a ek c = said g .own v a ek c ∧
    logged F g .own (reVault s y v) a ek c = (logged F g .own v a ek c).map (reEvent s y) ∧
    closing g .own (reVault s y v) a ek c = closing g .own v a ek c ∧
    update (reVault s y v).ring a (ringed F g .own (reVault s y v) a ek c) =
      (reVault s y (v.after v a (ringed F g .own v a ek c) c)).ring ∧
    ∀ n rid b share N, c = .keep n rid b share N → (ringed F g .own (reVault s y v) a ek c).held = (ringed F g .own v a ek c).held := by
  suffices _ ∧ _ ∧ _ ∧ _ from ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, by
    rintro r rid handle share N rfl
    have e := congrArg (fun f => (f a).held) this.2.2.2
    by_cases z : a = s
    · subst z; simpa [reVault, reRing, Vault.after, Vault.note] using e
    · simpa [reVault, reRing, Vault.after, Vault.note, update_of_ne z] using e⟩
  have coin {me : Number} (i : ¬ (me.val < 128 ∧ v.Stray a a.2)) (j) (z : coinAt (kem := kem) a me = .held j) : ¬ v.Stray a j := by
    unfold coinAt at z; split at z <;> cases z; exact fun w => i ⟨‹_›, w⟩
  have same : update (reVault s y v).ring a ((reVault s y v).ring a) = (reVault s y { v with ring := update v.ring a (v.ring a) }).ring := by
    simp only [update_eq_self]
  have ring (r r' : Ring kem) (w : Vault L kem) (e : w.ring = update v.ring a r) (e' : a ≠ s → w.origin s = v.origin s ∧ r' = r)
      (e'' : a = s → r' = reRing y (w.origin s = none ∧ s.1 ≠ 0) r) : update (reVault s y v).ring a r' = (reVault s y w).ring := by
    simp only [reVault, e]
    by_cases z : a = s
    · subst z; simp [e'' rfl]
    · rw [update_comm (Ne.symm z), update_of_ne (Ne.symm z), (e' z).1, (e' z).2]
  rcases c with ⟨j, x⟩ | ⟨me, fresh, d, view⟩ | ⟨r, me, fresh, k, tid, d⟩ | ⟨r, me, k, tid, got⟩ | ⟨r, me, k, rid, pad⟩ | ⟨ref, x⟩ | ⟨ref, x, t⟩ |
    ⟨r, rid, handle, share, N⟩
  · have := re_look (g := g) (y := y) (u := .held j) (x := .base x) o n fun _ z => by cases z; exact f
    exact ⟨this.1, this.2, rfl, same⟩
  · have := re_look (g := g) (y := y) (x := .draw me fresh d view) o n (coin f)
    exact ⟨this.1, this.2, rfl, same⟩
  · have := re_look (g := g) (y := y) (x := .capsule me fresh k tid) o n (coin fun z => f (.inl z))
    have e : capsule g .own (reVault s y v) a ek me fresh k tid d = capsule g .own v a ek me fresh k tid d := congrArg _ this.1
    simp only [said, logged, closing, ringed, e, this.2, re_sent, true_and]
    refine ⟨rfl, rfl, ring _ _ _ rfl (fun z => ⟨rfl, by rw [re_ring z]⟩) fun z => ?_⟩
    subst z; rw [re_ring_self]; rfl
  · have e (z) : opened .own (reVault s y v) a r me k tid got z = opened .own v a r me k tid got z := congrArg (kem.decaps · got) re_dk
    have u {u} (i : u ≠ .hk) : v.label a u ≠ some (.hk s) := fun z => i (label_hk n z).2
    simp only [said, logged, closing, ringed, re_sent, true_and, e, re_marks, re_peek o]
    rcases z : (v.ring a).sent r k with _ | z'
    · exact ⟨rfl, by simp only [Vault.after, z]; exact same⟩
    refine ⟨by simp only [Option.elim, List.map_append]; rw [marks_re (u (u := .got _) nofun), marks_re (u (u := .sent ..) nofun)], ring _ _ _ ?_ (fun z => ⟨?_, by rw [re_ring z]⟩) fun z => ?_⟩
    · simp only [Vault.after]; split <;> rfl
    · simp only [Vault.after]; split <;> rfl
    · subst z; rw [re_ring_self]; simp only [Vault.after]; split <;> rfl
  · have := re_look (g := g) (y := y) (a := a) (u := .made r k) (x := .point rid (min me k) (max me k) pad) o n nofun
    exact ⟨this.1, this.2, rfl, same⟩
  · have := re_look (g := g) (y := y) (a := a) (u := refAt ref) (x := .tag x) o n fun _ z => by cases ref <;> cases z; exact f
    exact ⟨this.1, this.2, rfl, same⟩
  · have := re_look (g := g) (y := y) (a := a) (u := refAt ref) (x := .tag x) o n fun _ z => by cases ref <;> cases z; exact f
    exact ⟨congrArg (fun c : Key => decide (c = t)) this.1, this.2, rfl, same⟩
  · have p (j : Party) := re_look (g := g) (y := y) (a := a) (u := .made r (newNo j)) (x := .stored rid (min a.2 j) (max a.2 j)) o n nofun
    have e : pairs g (reVault s y v) a r rid = pairs g v a r rid := funext fun j => by simp only [pairs, p]
    have q := re_look (g := g) (y := y) (a := a) (u := .hk) (x := .coinKey handle (record F a.2 share N (pairs g v a r rid))) o n nofun
    have q' : look g (reVault s y v) a .hk (.coinKey handle (record F a.2 share N (pairs g (reVault s y v) a r rid))) =
      look g v a .hk (.coinKey handle (record F a.2 share N (pairs g v a r rid))) := by rw [e]; exact q.1
    simp only [said, logged, closing, ringed, q', e, q.2, true_and, List.map_append, stored, p, List.map_flatMap]
    refine ⟨?_, ring _ _ _ rfl (fun z => ⟨update_of_ne (Ne.symm z) .., by rw [re_ring z]⟩) fun z => ?_⟩
    · congr 2; funext j; split <;> rfl
    · subst z; rw [re_ring_self]; simp [reRing, Vault.after]
theorem re_after (n : List (Event L kem.CT)) (r r') (e : update (reVault s y v).ring a r' = (reVault s y (v.after v a r c)).ring)
    (z : ∀ n rid b share N, c = .keep n rid b share N → r'.held = r.held) :
    (reVault s y v).after (more (reVault s y v) (n.map (reEvent s y))) a r' c = reVault s y (v.after (more v n) a r c) := by
  rcases c with _ | _ | _ | ⟨m, me, k, tid, got⟩ | _ | _ | _ | _
  case link =>
    simp only [Vault.after, re_sent] at e ⊢
    change (match ((v.ring a).sent m k).bind fun y => (v.dest a m k).map (y.1, ·) with | some (c, d) => _ | none => _) = _
    split at e <;> rename_i i <;> simp only [i] <;> simp only [reVault, more, List.map_append] at e ⊢ <;> rw [e]
  case keep =>
    simp only [Vault.after, reVault, more, List.map_append, Vault.note, List.map_cons, z _ _ _ _ _ rfl] at e ⊢
    rw [e]; rfl
  all_goals simp only [Vault.after, reVault, more, List.map_append] at e ⊢; rw [e]; try rfl
theorem re_aimed {b r me k tid d} : .aimed b r me k tid d ∈ l.map (reMark s y) ↔ .aimed b r me k tid d ∈ l := by
  refine ⟨fun m => ?_, fun m => List.mem_map.2 ⟨_, m, rfl⟩⟩
  obtain ⟨e, m, z⟩ := List.mem_map.1 m
  cases e <;> cases z; exact m
theorem re_warned (x : Door L kem) : warned (l.map (reMark s y)) (reVault s y v) x = warned l v x ∧
    (warned l v x).map (reMark s y) = warned l v x := by
  rcases x with ⟨a, ek, c⟩ | _ | _ | _ | _ <;> try exact ⟨rfl, rfl⟩
  have : Odd (l.map (reMark s y)) (reVault s y v) a c ↔ Odd l v a c := by
    rcases c with _ | _ | _ | _ | _ | ⟨_ | _, _⟩ | ⟨_ | _, _, _⟩ | _ <;> simp only [Odd, re_aimed, re_sent] <;> rfl
  simp only [warned, this, true_and, List.map_append]
  congr 1
  · cases c <;> rfl
  · split <;> rfl
/-- A call that is not odd and does not show the secret gives one reply, and the states go on side by side. -/
theorem re_step (o : s ∉ v.fallen) (n : Linked v) {x : Door L kem} (f : ∀ share, x ≠ .fall s share) (d : .odd ∉ warned l v x)
    (p : ∀ keys, x = .pick keys → v.origin s = none) :
    step F g x (reSt s y (v, l)) = ((step F g x (v, l)).1, reSt s y (step F g x (v, l)).2) := by
  suffices turn F g .own x (reVault s y v) = ((turn F g .own x v).1, reVault s y (turn F g .own x v).2) ∧
      news F g .own x (reVault s y v) = (news F g .own x v).map (reEvent s y) ∧
      noted F (reVault s y v) (reVault s y (turn F g .own x v).2) x (turn F g .own x v).1 =
        (noted F v (turn F g .own x v).2 x (turn F g .own x v).1).map (reMark s y) by
    simp only [step, reSt, added, this, re_warned, List.map_append, List.map_map]; rfl
  rcases x with ⟨a, ek, c⟩ | ⟨k, x⟩ | ⟨a, share⟩ | _ | keys
  · obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := re_call (F := F) (g := g) (y := y) (l := l) (ek := ek) (a := a) (c := c) o n fun z => d (by simp [warned, z])
    refine ⟨by simp only [turn, e₁, e₂, re_after _ _ _ e₄ e₅], ?_, ?_⟩
    · have (v : Vault L kem) : news F g .own (.key a ek c) v = (match c with | .keep .. => closing g .own v a ek c | _ => []) ++
        logged F g .own v a ek c := by cases c <;> rfl
      rw [this, this, e₂, e₃, List.map_append]; cases c <;> rfl
    have sh (ref) : (reVault s y v).shut a ref = v.shut a ref := by simp only [Vault.shut, re_label]; rfl
    rcases c with _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | ⟨r, rid, handle, share, N⟩ <;> try rfl
    · simp only [noted, re_sent]; split <;> rfl
    · simp only [noted, sh]; cases v.shut a _ <;> rfl
    · generalize (turn F g .own (.key a ek (.test ..)) v).1 = b
      cases b; · rfl
      simp only [noted, sh]; cases v.shut a _ <;> rfl
    · have h : ((reVault s y (turn F g .own (.key a ek (.keep r rid handle share N)) v).2).ring a).held =
          ((turn F g .own (.key a ek (.keep r rid handle share N)) v).2.ring a).held := by
        by_cases z : a = s
        · subst z; rw [re_ring_self]; simp [reRing, turn, Vault.after]
        · rw [re_ring z]
      have h' : ((reVault s y v).ring a).hk = if a = s then y else (v.ring a).hk := by
        by_cases z : a = s
        · subst z; rw [re_ring_self, if_pos rfl]; rfl
        · rw [re_ring z, if_neg z]
      generalize turn F g .own (.key a ek (.keep r rid handle share N)) v = w at h ⊢
      simp only [noted, sh, h, h', List.map_cons, reMark, apply_ite (List.map (reMark s y)), List.map_nil]
  · exact ⟨by simp only [turn, re_shown o]; rfl, rfl, rfl⟩
  · have z : a ≠ s := fun z => f share (z ▸ rfl)
    have e : news F g .own (.fall a share) (reVault s y v) = news F g .own (.fall a share) v := by simp only [news, re_ring z]; rfl
    have e' : (news F g .own (.fall a share) v).map (reEvent s y) = news F g .own (.fall a share) v := by
      simp only [news]; cases v.origin a <;> simp [reEvent, z]
    refine ⟨Prod.ext (update_of_ne z ..) ?_, e.trans e'.symm, rfl⟩
    have i (v : Vault L kem) : (turn F g .own (.fall a share) v).2 =
      { more v (news F g .own (.fall a share) v) with fallen := insert a v.fallen } := rfl
    simp only [i, e]
    simp only [reVault, more, List.map_append, e']
  · exact ⟨rfl, rfl, rfl⟩
  · refine ⟨Prod.ext rfl ?_, rfl, rfl⟩
    have e : (fun a => picked (· ∈ v.fallen) keys a ((reVault s y v).start a)) =
        update (fun a => picked (· ∈ v.fallen) keys a (v.start a)) s (reRing y (s.1 ≠ 0) (picked (· ∈ v.fallen) keys s (v.start s))) := by
      funext a
      by_cases z : a = s
      · subst z; by_cases w : a.1 = 0 <;> simp [reVault, reRing, picked, w]
      · simp [reVault, update_of_ne z]
    simp only [turn, reVault, p keys rfl, true_and] at e ⊢
    rw [e]
end Graupel.Reshare.Moves.Rare.Hk
