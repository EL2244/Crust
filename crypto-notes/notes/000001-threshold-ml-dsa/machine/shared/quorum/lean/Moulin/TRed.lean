import Moulin.TRel
import Moulin.JStepE
/-! The commands of the reduction pass the clock of the model. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {W : Num → Com} {U : Setup} {E : Env} {pad : Orc.Pad}
  {C : Clock} {s : Shadow} {T : Time} {c : CSt}

/-- After the command x: the times agree if the numbers of processes do, and these agree but after a start. -/
def Keeps2 (W : Num → Com) (C : Clock) (s : Shadow) (T : Time) (x : Timed XQ) (st : Prop) (r : Threshold.Ans × Shadow) (c' : CSt) : Prop :=
  (c'.procs.length = r.2.cnt → Sync W r.2 (later C s.w T r.2.w.procs.length x) c') ∧ (st ∨ c'.procs.length = r.2.cnt)
theorem keeps_of {x st r c'} (h : Sync W r.2 (later C s.w T r.2.w.procs.length x) c') : Keeps2 W C s T x st r c' := ⟨fun _ => h, .inr h.len.2.2⟩

theorem start_easy (p e other a b inp coins) : Asks Easy (red code room W U E pad s (.start p e other a b inp coins)) := by
  simp only [red]
  split
  · split
    · refine LazyTools.asks_bind (askH_only (fun _ => trivial) _) fun _ => LazyTools.asks_bind ?_ fun _ => LazyTools.asks_map (onto_easy ..) _
      generalize accepted room W U s.w p e other a b inp.nat coins.nat _ _ = k
      cases k with
      | none => trivial
      | some k =>
        simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        split
        · exact ⟨trivial, fun _ => trivial⟩
        · exact ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩
    · trivial
  · trivial

theorem thru_start (hW : ∀ d, (W d).Fit) (h : Sync W s T c) (p e other a b inp seed) :
    Thru C.model (Keeps2 W C s T (.base (.start p e other a b inp seed)) True)
      (red code room W U E pad s (.start p e other a b inp (stamp C T.now seed))) c := by
  have idle : Keeps2 W C s T (.base (.start p e other a b inp seed)) True (.seen [], s) c := keeps_of (by simp only [later, if_true]; exact h)
  simp only [red]
  split
  case h_2 => exact idle
  next ek x _ _ =>
  split
  case isFalse => exact idle
  next hon =>
  have sub : ∀ (z : Bool), T.acts ⊆ if z then (p, T.now) :: T.acts else T.acts := fun z => by
    cases z
    · exact List.Subset.refl _
    · exact List.subset_cons_self ..
  refine Thru.bind (thru_aside (askH_only (fun _ => trivial) _) fun v => ?_)
  generalize hk : accepted room W U s.w p e other a b inp.nat (stamp C T.now seed).nat x.1 (num (bytesOf v)) = k
  cases k with
  | none =>
    refine Thru.bind (T := .ret RAns.quiet) (Thru.map (thru_aside (onto_aside ..) fun l => keeps_of ?_))
    simp only [later, List.length_append, List.length_cons, List.length_nil, Nat.add_eq_left, Nat.succ_ne_zero, if_false]
    exact h.push (k := none) (X := ⟨party p, 0, false⟩) rfl rfl rfl rfl rfl (sub _) rfl (List.append_nil _).symm (fun _ => .inl) (fun _ => .inl) nofun
  | some k =>
    have l72 : (stamp C T.now seed).nat.length = 72 := (of_decide_eq_true (Option.filter_eq_some_iff.1 hk).2).1
    have oc : Octs 72 (stamp C T.now seed).nat := ⟨l72, st_isBytes_nat _⟩
    have nm := stamp_num h.now.2 l72
    have go : ∀ {α : Type} (f : RAns K → Orc α) (g : RAns K → α → Threshold.Ans × Shadow) (F : Face),
        (∀ y l, ∃ P : Proc (Bytes × Nat), P.who = p ∧ P.task.coins = (stamp C T.now seed).nat ∧ (g y l).2.w.procs = s.w.procs ++ [P] ∧
          (g y l).2.ix = s.ix ++ [some (s.cnt, F)] ∧ (g y l).2.cnt = s.cnt + 1) →
        Thru C.model (fun y c' => Thru C.model (Keeps2 W C s T (.base (.start p e other a b inp seed)) True)
          ((onto (askR E pad) (f y)).map (g y)) c')
          (.ask (.task (party p) k.1 k.2 (num ((stamp C T.now seed).nat.drop 64)) (yAt (stamp C T.now seed).nat 0)) .ret) c := fun f g F hg => by
      refine ⟨⟨fun _ _ _ _ _ z => by cases z; rw [nm, h.now.1]; rfl, nofun⟩, fun y => Thru.map (thru_aside (onto_aside ..) fun l => ⟨fun n => ?_, .inl trivial⟩)⟩
      obtain ⟨P, rfl, g2, g3, g4, g5⟩ := hg y l
      have no : obs C.model c (.task (party P.who) k.1 k.2 (num ((stamp C T.now seed).nat.drop 64)) (yAt (stamp C T.now seed).nat 0)) y = c → False :=
        fun z => by rw [z, g5, h.len.2.2] at n; omega
      cases y <;> try exact (no rfl).elim
      have rep : ∀ u v, (party P.who, u, v, c.now / C.model.per, yAt (stamp C T.now seed).nat 0) ∈ c.draws →
          (s.w.procs.any fun Q => Q.who = P.who ∧ Q.task.coins = (stamp C T.now seed).nat) = true := fun u v m => by
        obtain ⟨Q, q1, q2, q3, q4, q5, q6⟩ := h.draws _ m
        exact List.any_eq_true.2 ⟨Q, q1, decide_eq_true ⟨Blk.party_inj hW q2 hon q3, coins_eq q4 oc (q5.trans (by rw [nm, h.now.1]; rfl)) q6⟩⟩
      simp only [later, g3, List.length_append, List.length_cons, List.length_nil, Nat.add_eq_left, Nat.succ_ne_zero, if_false]
      refine h.push (k := some F) g3 g4 g5 rfl rfl (sub _) rfl rfl (fun d m => ?_) (fun v m => ?_) fun _ => ⟨rfl, h.now.1, fun z => ?_, hon⟩
      · rcases List.mem_cons.1 m with rfl | m
        · exact .inr ⟨hon, rfl, g2 ▸ oc, by rw [g2, nm, h.now.1]; rfl, by rw [g2]⟩
        · exact .inl m
      · simp only [obs, CSt.drew] at m
        split at m
        · next z =>
          rcases List.mem_cons.1 m with rfl | m
          · exact .inr ⟨hon, rfl, by simp only [rep _ _ z, if_true, h.now.1]; exact List.mem_cons_self⟩
          · exact .inl m
        · exact .inl m
      · exact rep _ _ (of_decide_eq_true z)
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine Thru.bind ?_
    by_cases z : e = .batch
    · rw [if_pos z]
      refine go _ _ _ fun _ _ => ⟨_, ?_, ?_, rfl, rfl, rfl⟩ <;> rfl
    · rw [if_neg z]
      refine ⟨(aside_fine (q := .okRun ..) trivial).1, fun _ => go _ _ _ fun _ _ => ⟨_, ?_, ?_, rfl, rfl, rfl⟩⟩ <;> rfl

theorem thru_call (h : Sync W s T c) {n e inp msg P x} (hP : s.w.procs[n]? = some P) (hx : T.procs[n]? = some x) (hl : ¬ x.1 + C.life ≤ T.now) :
    Thru C.model (Keeps2 W C s T (.base (.call n e inp msg)) False) (red code room W U E pad s (.call n e inp msg)) c := by
  have lt : ∀ m, later C s.w T m (.base (.call n e inp msg) : Timed XQ) = if x.2 then { T with acts := (P.who, T.now) :: T.acts } else T := fun _ => by
    simp only [later, hP, hx, if_neg hl]
  have t : ∀ T' : Time, T' = (if x.2 then { T with acts := (P.who, T.now) :: T.acts } else T) →
      T'.now = T.now ∧ T'.procs = T.procs ∧ T.acts ⊆ T'.acts ∧ (x.2 = true → (P.who, T.now) ∈ T'.acts) := fun _ z => by
    subst z; split
    · exact ⟨rfl, rfl, List.subset_cons_self .., fun _ => List.mem_cons_self⟩
    · next z => exact ⟨rfl, rfl, List.Subset.refl _, fun y => absurd y z⟩
  simp only [red, hP]
  split
  case isFalse =>
    obtain ⟨t1, t2, t3, -⟩ := t _ (lt s.w.procs.length)
    exact keeps_of ⟨⟨h.now.1.trans t1.symm, t1 ▸ h.now.2⟩, t2 ▸ h.len, t2 ▸ h.procs, h.draws,
      fun a m => let ⟨p, b1, b2, b3⟩ := h.acts a m; ⟨p, b1, b2, t3 b3⟩⟩
  refine Thru.bind ?_
  cases hj : s.ix.getD n none with
  | none =>
    refine Thru.map (thru_aside (onto_aside ..) fun l => keeps_of ?_)
    obtain ⟨t1, t2, t3, -⟩ := t _ (lt (s.w.procs.set n _).length)
    exact h.put (f := (·.2)) hP rfl rfl rfl (by rw [hj]; rfl) rfl t1 t2 t3 rfl rfl rfl fun _ => .inl
  | some j =>
    obtain ⟨Q, y, X, a1, a2, a3, a4, a5, a6, a7⟩ := h.procs n j hj
    cases hP.symm.trans a1; cases hx.symm.trans a2
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine Thru.mono (fun y c' k => Thru.map (thru_aside (onto_aside ..) fun l => keeps_of ?_))
      (thru_toward _ (cmds_toward U j.2 (party P.who) j.1 e inp.nat msg.nat) a3 (by rw [a5, h.now.1]; exact Nat.not_le.1 hl))
    obtain ⟨t1, t2, t3, t4⟩ := t _ (lt (s.w.procs.set n _).length)
    refine h.put (f := fun i => advance U i.2 e inp.nat (cmds U j.2 (party P.who) j.1 e inp.nat msg.nat ≠ []) y) hP rfl rfl rfl
      (by rw [hj]) rfl t1 t2 t3 k.1 k.2.1 k.2.2.1 fun v m => (k.2.2.2 v m).imp_right fun ⟨z, b⟩ => ?_
    subst b
    exact ⟨a7, a4, h.now.1 ▸ t4 (a6 z)⟩

theorem thru_copy (h : Sync W s T c) (n kg) :
    Thru C.model (Keeps2 W C s T (.base (.copy n kg)) False) (red code room W U E pad s (.copy n kg)) c := by
  have idle : Keeps2 W C s T (.base (.copy n kg)) False (.seen [], s) c := keeps_of (by simp only [later, if_true]; exact h)
  simp only [red]
  split
  case h_2 => exact idle
  next P hP =>
  split
  case isFalse => exact idle
  refine Thru.map ?_
  cases hj : s.ix.getD n none with
  | none =>
    refine keeps_of ?_
    simp only [later, List.length_append, List.length_cons, List.length_nil, Nat.add_eq_left, Nat.succ_ne_zero, if_false]
    exact h.push (k := none) (X := ⟨party P.who, 0, false⟩) rfl rfl rfl rfl rfl (List.Subset.refl _) rfl (List.append_nil _).symm (fun _ => .inl)
      (fun _ => .inl) nofun
  | some j =>
    obtain ⟨Q, y, X, a1, a2, a3, a4, a5, a6, a7⟩ := h.procs n j hj
    cases hP.symm.trans a1
    refine ⟨⟨nofun, nofun⟩, fun _ => keeps_of ?_⟩
    simp only [later, List.length_append, List.length_cons, List.length_nil, Nat.add_eq_left, Nat.succ_ne_zero, if_false, obs, CSt.image, a3]
    exact h.push (k := some j.2) (X := { X with second := true }) rfl rfl rfl rfl rfl (List.Subset.refl _) rfl rfl (fun _ => .inl) (fun _ => .inl)
      fun _ => ⟨a4, by rw [List.getD_eq_getElem?_getD, a2]; exact a5, fun _ => rfl, a7⟩

theorem red_thru (hW : ∀ d, (W d).Fit) (h : Sync W s T c) {x : Timed XQ} {q : Cmd XQ} (e : inner C s.w T x = some q) :
    ∃ st, (st → Asks Easy (red code room W U E pad s q)) ∧ Thru C.model (Keeps2 W C s T x st) (red code room W U E pad s q) c := by
  cases x with
  | tick d => cases e
  | base x =>
    cases x with
    | xof p =>
      cases e
      exact ⟨False, nofun, Thru.map (thru_aside (askR_only (fun _ => trivial) (fun _ => trivial) ..) fun _ => keeps_of h)⟩
    | make p =>
      cases e
      refine ⟨False, nofun, ?_⟩
      simp only [red]
      split
      · refine ⟨(aside_fine (q := .ek _) trivial).1, fun a => ?_⟩
        cases a <;> first | exact Thru.map (thru_aside (onto_aside ..) fun _ => keeps_of (h.same rfl rfl rfl)) | exact fun b => b.elim
      · exact keeps_of h
    | claim p ek =>
      cases e
      refine ⟨False, nofun, ?_⟩
      simp only [red]
      split
      · refine Thru.map (thru_aside ?_ fun _ => keeps_of (h.same rfl rfl rfl))
        split
        · exact ⟨trivial, fun _ => trivial⟩
        · trivial
      · exact keeps_of h
    | start p en other a b inp seed => cases e; exact ⟨True, fun _ => start_easy .., thru_start hW h ..⟩
    | call n en inp msg =>
      simp only [inner] at e
      split at e
      · next P y hP hy =>
        split at e
        · cases e
        · next z => cases e; exact ⟨False, nofun, thru_call h hP hy z⟩
      · cases e
    | copy n kg => cases e; exact ⟨False, nofun, thru_copy h n kg⟩
    | hear p inp =>
      cases e
      refine ⟨False, nofun, ?_⟩
      simp only [red]
      split
      · refine Thru.bind (thru_aside ?_ fun _ => Thru.map (thru_aside (onto_aside ..) fun _ => keeps_of h))
        cases hearRead (W p.1) p.2 inp.nat with
        | none => trivial
        | some x => exact ⟨trivial, fun _ => trivial⟩
      · exact keeps_of h
end Threshold.Moulin
