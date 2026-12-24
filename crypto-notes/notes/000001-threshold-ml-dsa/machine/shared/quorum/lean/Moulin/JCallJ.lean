import Moulin.JCallD
/-! The model follows the specification in a dispute. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {L : Lim} {Ω : Pt → Big} {E : Env} {U : Setup} {b : BK} {h : Nat} {k : Bytes}

theorem v_told (a : At b h k) : Val L Ω (told h) b (.msg {} [] [k]) := by
  obtain rfl := a.val
  exact .of _ b rfl (.refl b) id fun _ => rfl
theorem v_runHash (a : At b h k) (rid : Y) (i j : Place) : Val L Ω (RO.runHash h rid i j) b (Spec.runHash (opsOf Ω E) k rid i j) :=
  (y_derive (E := E) a _).bind fun _ _ _ z => v_eval (E := E) z.1 _
/-- T decides p. -/
abbrev Tests (L : Lim) (Ω : Pt → Big) (T : BP K Bool) (b : BK) (p : Prop) : Prop := Yields L Ω T b fun x _ => (x = true ↔ p)
attribute [local irreducible] readTen termIn in
theorem t_agrees (a : At b h k) (st : Claim) : Tests L Ω (agrees h st) b (Agrees (opsOf Ω E) k st) := by
  unfold agrees Agrees
  cases st.ty with
  | view y w => exact (y_derive (E := E) a _).bind fun _ _ _ z => (v_eval (E := E) z.1 _).map fun _ _ _ e => by rw [e]; exact decide_eq_true_iff
  | echo th nm x => exact (v_check (E := E) a _ _ _).mono fun _ _ _ e => by rw [e]; exact decide_eq_true_iff
  | run rid => exact (v_runHash (E := E) a _ _ _).map fun _ _ _ e => by rw [e]; exact decide_eq_true_iff
  | term rid p n x => exact (v_eval (E := E) a _).map fun _ _ _ e => by rw [e]; exact decide_eq_true_iff
theorem t_printed (a : At b h k) (st : Claim) : Tests L Ω (printed h st) b (Printed (opsOf Ω E) k st) :=
  (v_runHash (E := E) a _ _ _).map fun _ _ _ e => by rw [e]; exact decide_eq_true_iff
attribute [local irreducible] readTen ticketCall in
theorem t_ticketed (a : At b h k) (st : Claim) (tk : Bytes) : Tests L Ω (ticketed h st tk) b (Ticketed (opsOf Ω E) k st tk) := by
  unfold ticketed Ticketed
  cases st.ty with
  | term rid p n x => exact (v_check (E := E) a _ _ _).mono fun _ _ _ e => by rw [e]; exact decide_eq_true_iff
  | _ => exact .ret ⟨fun _ => trivial, fun _ => rfl⟩
variable {pk : Place → Nat} {ks : Place → Bytes} {G : List Place}
theorem v_notes (hk : ∀ l ∈ G, At b (pk l) (ks l)) (cx : Y) (me who : Place) :
    Val L Ω (notes pk cx me who G) b (G.map fun l => noteOf (opsOf Ω E) (ks l) cx me l who) :=
  Yields.eachv G fun l hl _ g => (v_eval (E := E) ((hk l hl).ext g.ext) _).mapv
theorem zip_self {α β : Type} (l : List α) (g : α → β) : l.zip (l.map g) = l.map fun a => (a, g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.zip_cons_cons, ih]; rfl
attribute [local irreducible] Vouched in
theorem t_vouched (hk : ∀ l ∈ G, At b (pk l) (ks l)) (f : Nat) (cx : Y) (me i : Place) (slots : Place → Bytes) :
    Tests L Ω (vouched pk f cx me i G slots) b (Vouched f i (G.map fun l => (l, decide (slots l = noteOf (opsOf Ω E) (ks l) cx l me i)))) :=
  (Yields.eachv (g := fun l => decide (slots l = noteOf (opsOf Ω E) (ks l) cx l me i)) G fun l hl _ g =>
    v_check (E := E) ((hk l hl).ext g.ext) _ _ _).map fun _ _ _ e => by rw [e, zip_self]; exact decide_eq_true_iff
/-- A test that must pass, and one that must fail. -/
theorem need {T : BP K Bool} {p : Prop} {R : BP K (RAns K)} {v z : RAns K} {d : ∀ a : Bool, Decidable (¬ a = true)} (t : Tests L Ω T b p)
    (no : ¬ p → z = v) (yes : p → ∀ b', Grows b b' → Val L Ω R b' v) : Val L Ω (T.bind fun a => @ite _ (¬ a = true) (d a) (.ret z) R) b v :=
  t.bind fun a b' g e => by
    by_cases c : a = true
    · rw [if_neg (not_not.2 c)]; exact yes (e.1 c) b' g
    · rw [if_pos c]; exact .ret (no fun q => c (e.2 q))
theorem bar {T : BP K Bool} {p : Prop} {R : BP K (RAns K)} {v z : RAns K} {d : ∀ a : Bool, Decidable (a = true)} (t : Tests L Ω T b p)
    (no : p → z = v) (yes : ¬ p → ∀ b', Grows b b' → Val L Ω R b' v) : Val L Ω (T.bind fun a => @ite _ (a = true) (d a) (.ret z) R) b v :=
  t.bind fun a b' g e => by
    by_cases c : a = true
    · rw [if_pos c]; exact .ret (no (e.1 c))
    · rw [if_neg c]; exact yes (fun q => c (e.2 q)) b' g

attribute [local irreducible] fellows Vouched Agrees Printed Ticketed agrees printed ticketed vouched notes told RO.runHash Spec.runHash Claim.Form in
theorem hear_on (c : Cmt) (d : Nat) (me : Place) (x : File) (hk : ∀ l ∈ fellows c me, At b (pk l) (x.pk l)) (y : Hear) :
    Val L Ω (hearOn agrees c d me x.name pk y) b (disputeCall (opsOf Ω E) c d me x y) := by
  have up : ∀ {b'}, Grows b b' → ∀ l ∈ fellows c me, At b' (pk l) (x.pk l) := fun g l hl => (hk l hl).ext g.ext
  unfold hearOn disputeCall
  cases y with
  | row =>
    exact (Yields.eachv (g := fun l => (Spec.runHash (opsOf Ω E) (x.pk l) x.name me l).take 64) _ fun l hl _ g =>
      (v_runHash (E := E) (up g l hl) _ _ _).mapv).bindv fun _ g1 => (v_hashP (E := E) _).bindv fun _ g2 => (v_hashP (E := E) _).bindv fun _ g3 =>
      (v_notes (E := E) (up ((g1.trans g2).trans g3)) _ _ _).mapv
  | accuse st tk =>
    dsimp only
    by_cases z : st.name = x.name ∧ st.i = me ∧ st.j ∈ fellows c me ∧ st.Form
    case neg => rw [if_pos z]; exact .ret (if_neg fun q => z q.1).symm
    rw [if_neg (not_not.2 z)]
    refine need (t_ticketed (E := E) (hk _ z.2.2.1) st tk) (fun n => (if_neg fun q => n q.2.1).symm) fun p1 _ g1 =>
      bar (t_agrees (E := E) (up g1 _ z.2.2.1) st) (fun n => (if_neg fun q => q.2.2.1 n).symm) fun p2 _ g2 =>
      need (t_printed (E := E) (up (g1.trans g2) _ z.2.2.1) st) (fun n => (if_neg fun q => n q.2.2.2).symm) fun p3 _ g3 => ?_
    rw [if_pos ⟨z, p1, p2, p3⟩]
    exact (v_hashP (E := E) _).bindv fun _ g4 => (v_hashP (E := E) _).bindv fun _ g5 =>
      (v_notes (E := E) (up ((((g1.trans g2).trans g3).trans g4).trans g5)) _ _ _).mapv
  | witness i j dg t =>
    dsimp only
    by_cases z : i ∈ fellows c me ∧ i ≠ j ∧ (j = me ∨ j ∈ fellows c me)
    case neg => rw [if_pos z, if_pos z]; exact .ret rfl
    rw [if_neg (not_not.2 z), if_neg (not_not.2 z)]
    refine (v_hashP (E := E) _).bindv fun _ g1 => need (p := t = noteOf (opsOf Ω E) (x.pk i) (pubH (opsOf Ω E) (.ctx d x.name dg)) i me i)
      ((v_check (E := E) (up g1 _ z.1) _ _ _).mono fun _ _ _ e => by rw [e]; exact decide_eq_true_iff) (fun n => (if_neg n).symm) fun p _ g2 => ?_
    rw [if_pos p]
    refine (v_notes (E := E) (ks := x.pk) (fun l hl => up (g1.trans g2) l ?_) _ _ _).mapv
    split at hl
    · cases hl
    · next n => cases List.mem_singleton.1 hl; exact z.2.2.resolve_left n
  | «show» st slots =>
    dsimp only
    by_cases z : st.name = x.name ∧ st.j = me ∧ st.i ∈ fellows c me ∧ st.Form
    case neg => rw [if_pos z]; exact .ret (if_neg fun q => z q.1).symm
    rw [if_neg (not_not.2 z)]
    refine (v_hashP (E := E) _).bindv fun _ g1 => (v_hashP (E := E) _).bindv fun _ g2 =>
      need (t_vouched (E := E) (up (g1.trans g2)) _ _ _ _ _) (fun n => (if_neg fun q => n q.2.1).symm) fun p1 _ g3 =>
      need (t_printed (E := E) (up ((g1.trans g2).trans g3) _ z.2.2.1) st) (fun n => (if_neg fun q => n q.2.2.1).symm) fun p2 _ g4 =>
      need (t_agrees (E := E) (up (((g1.trans g2).trans g3).trans g4) _ z.2.2.1) st) (fun n => (if_neg fun q => n q.2.2.2).symm) fun p3 _ g5 => ?_
    rw [if_pos ⟨z, p1, p2, p3⟩]
    exact v_told (up ((((g1.trans g2).trans g3).trans g4).trans g5) _ z.2.2.1)
  | held i dg slots =>
    dsimp only
    by_cases z : i ∈ fellows c me
    case neg => rw [if_pos z, if_neg z]; exact .ret rfl
    rw [if_neg (not_not.2 z), if_pos z]
    exact (v_hashP (E := E) _).bindv fun _ g1 => (t_vouched (E := E) (up g1) _ _ _ _ _).map fun a _ _ e => by
      rw [show a = decide _ from Bool.eq_iff_iff.2 (e.trans decide_eq_true_iff.symm)]
/-- The call on the disk d gives the answer of the specification on its stored share x. -/
theorem hear_box {p : Party} {d : RDisk} {x : File} (hd : DiskBox U b p d x) (y : Hear) :
    Val L Ω (hearOn agrees (U.com p.1) p.1 (oldId p.2) x.name d.pk y) b (disputeCall (opsOf Ω E) (U.com p.1) p.1 (oldId p.2) x y) :=
  hear_on _ _ _ x (fun l hl => by
    obtain ⟨a, c⟩ := List.mem_filter.1 hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 a
    exact hd.pk j (mem_parties.1 hj) fun e => of_decide_eq_true c (by rw [e])) y
/-- The command, at an honest party whose first disk of this name is d. The world stays. -/
theorem hear_play {t : RWorld K} {p : Party} {d : RDisk} {x : File} (hG : Good Ω b) (hd : DiskBox U b p d x)
    (hp : p.2.val < (U.com p.1).N ∧ (U.com p.1).cor p.2 = false) (hf : (t.disk p).find? (·.name = x.name) = some d) (y : Hear) :
    ∃ b', Gives Ω (playR codec L U E (give [.hear p x.name y]) t b) ((disputeCall (opsOf Ω E) (U.com p.1) p.1 (oldId p.2) x y, t), b') ∧
      Grows b b' ∧ Good Ω b' := by
  obtain ⟨_, b', h1, h2, h3, rfl⟩ := ((hear_box (L := L) (E := E) hd y).mapv (f := (·, t))).run hG
  refine ⟨b', ?_, h2, h3⟩
  show Gives Ω (((rstep U L.cap E L.n false t (.hear p x.name y)).bind fun r => .ret (r.1, r.2)).via _ b) _
  rw [bind_ret]
  simp only [rstep, rhear, rhearBy, hf, if_pos hp]
  exact h1
end Threshold.Moulin
