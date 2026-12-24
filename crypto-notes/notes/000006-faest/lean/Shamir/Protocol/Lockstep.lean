import Shamir.Protocol.Setup
/-! Processes that follow the completed run show the same under any schedule. -/
namespace Faest.Shamir.Lock
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
variable {n : Nat} {G : Committee n}

/-- All messages that i waits for in step r have been sent. -/
def Arrived (F : Full G) (a : Sent n) (r : Nat) (i : Fin n) : Prop :=
  ∀ j, G.link (F.op r) j i = true → if F.corrupt j then G.place F.path j i r < (a j i).length else F.reach a r j

/-- The process of member i follows the steps and tests of F from step r on, sends msg, and ends with out. -/
inductive Tracks (F : Full G) (a : Sent n) (msg : Nat → Fin n → Fin n → Msg) (i : Fin n) (out : Output) : Nat → Proc n Output → Prop
  | done {r} : F.path.length ≤ r → Tracks F a msg i out r (.done out)
  | round {r send wait k} : r < F.path.length →
      (∀ j, send j = if G.link (F.op r) i j then some (msg r i j) else none) → (∀ j, wait j = G.link (F.op r) j i) →
      (∀ got, F.reach a (r + 1) i → (∀ j, got j = if G.link (F.op r) j i then msg r j i else []) → Tracks F a msg i out (r + 1) (k got)) →
      (∀ got, F.reach a r i → Arrived F a r i → (∀ j, got j = if G.link (F.op r) j i then msg r j i else []) →
        F.passes r i = false → k got = .stop) →
      Tracks F a msg i out r (.round send wait k)

theorem place_succ {path : List (Op n)} {r} (h : r < path.length) (i j) :
    G.place path i j (r + 1) = G.place path i j r + if G.link (opAt path r) i j then 1 else 0 := by
  have : opAt path r = path[r] := by simp [opAt, h]
  simp only [Committee.place, List.take_add_one, List.getElem?_eq_getElem h, Option.toList, List.countP_append, this, List.countP_singleton]

theorem place_mono {path : List (Op n)} {r s} (h : r ≤ s) (i j) : G.place path i j r ≤ G.place path i j s :=
  ((List.take_prefix_take_left h).sublist).countP_le

theorem place_inj {path : List (Op n)} {r s i j} (hr : r < path.length) (hs : s < path.length) (lr : G.link (opAt path r) i j = true)
    (ls : G.link (opAt path s) i j = true) (e : G.place path i j r = G.place path i j s) : r = s := by
  have a := place_succ (G := G) hr i j
  have b := place_succ (G := G) hs i j
  rw [ite_eq_left lr] at a; rw [ite_eq_left ls] at b
  rcases Nat.lt_trichotomy r s with l | l | l
  · have := place_mono (G := G) (path := path) (show r + 1 ≤ s from l) i j; omega
  · exact l
  · have := place_mono (G := G) (path := path) (show s + 1 ≤ r from l) i j; omega

theorem honest_of_reach {F : Full G} {a r i} (h : F.reach a r i) : F.Honest i := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih h.1

section
variable (F : Full G) (a : Sent n) (msg msg' : Nat → Fin n → Fin n → Msg)

def Pair (i j : Fin n) (k : Nat) (m m' : Msg) : Prop :=
  if F.corrupt i then m = m' ∧ (a i j)[k]? = some m else
    ∃ s, s < F.path.length ∧ G.link (F.op s) i j = true ∧ G.place F.path i j s = k ∧ F.reach a s i ∧ m = msg s i j ∧ m' = msg' s i j

def Ends (o o' : Fin n → Output) (i : Fin n) (s s' : Status Output) : Prop :=
  (s = .waiting ∧ s' = .waiting) ∨ (s = .stopped ∧ s' = .stopped) ∨ (s = .output (o i) ∧ s' = .output (o' i) ∧ F.reach a F.path.length i)

/-- What msg says of a corrupt sender is in its queue. -/
def Queued : Prop := ∀ r c i, F.corrupt c = true → G.link (F.op r) c i = true → G.place F.path c i r < (a c i).length →
  (a c i)[G.place F.path c i r]? = some (msg r c i)

theorem reach_le {F : Full G} {a r s i} (l : s ≤ r) (h : F.reach a r i) : F.reach a s i := by
  induction r with
  | zero => cases Nat.le_zero.1 l; exact h
  | succ r ih => exact (Nat.lt_or_eq_of_le l).elim (fun x => ih (Nat.le_of_lt_succ x) h.1) (· ▸ h)

theorem pair (hq : Queued F a msg) (hq' : Queued F a msg') (o o' : Fin n → Output) {i r p p'}
    (t : Tracks F a msg i (o i) r p) (t' : Tracks F a msg' i (o' i) r p') (h : F.reach a r i) (q q' : Fin n → List Msg)
    (hr : ∀ j, Rel (fun k => Pair F a msg msg' j i (G.place F.path j i r + k)) (q j) (q' j)) :
    (∀ j, Rel (fun k => Pair F a msg msg' i j (G.place F.path i j r + k)) ((p.run q).sent j) ((p'.run q').sent j)) ∧
      Ends F a o o' i (p.run q).status (p'.run q').status := by
  induction t generalizing p' q q' with
  | done l =>
    cases t' with
    | done _ => exact ⟨fun _ => .nil, .inr (.inr ⟨rfl, rfl, reach_le l h⟩)⟩
    | round l' => omega
  | @round r send wait k l hs hw go halt ih =>
    cases t' with
    | done l' => omega
    | @round _ send' wait' k' _ hs' hw' go' halt' =>
      have hi : F.corrupt i = false := honest_of_reach h
      have one (j) (t t' : List Msg) (z : Rel (fun k => Pair F a msg msg' i j (G.place F.path i j (r + 1) + k)) t t') :
          Rel (fun k => Pair F a msg msg' i j (G.place F.path i j r + k)) ((send j).toList ++ t) ((send' j).toList ++ t') := by
        rw [place_succ l] at z
        rw [hs, hs']
        split
        · rename_i c
          rw [ite_eq_left c] at z
          refine .cons ?_ (z.mono fun k m m' x => by rwa [Nat.add_assoc, Nat.add_comm 1] at x)
          simp only [Pair, hi]
          exact ⟨r, l, c, rfl, h, rfl, rfl⟩
        · rename_i c
          rw [ite_eq_right c] at z
          exact z
      have em (j) : (q' j).isEmpty = (q j).isEmpty := (hr j).isEmpty
      have ew : wait' = wait := funext fun j => (hw' j).trans (hw j).symm
      subst ew
      simp only [Proc.run, em]
      split
      case isFalse => exact ⟨fun j => one j _ _ .nil, .inl ⟨rfl, rfl⟩⟩
      rename_i full
      have hd (j) (c : G.link (F.op r) j i = true) :
          (if F.corrupt j then G.place F.path j i r < (a j i).length else F.reach a r j) ∧
          (q j).headD [] = msg r j i ∧ (q' j).headD [] = msg' r j i := by
        have ne : (q j).isEmpty = false := by simpa [hw, c] using List.all_eq_true.1 full j (List.mem_finRange j)
        have z := (hr j).head ne
        simp only [Pair, Nat.add_zero] at z
        split at z
        · rename_i cj
          have b := (List.getElem?_eq_some_iff.1 z.2).1
          rw [ite_eq_left cj]
          exact ⟨b, Option.some.inj (z.2.symm.trans (hq r j i cj c b)), z.1 ▸ Option.some.inj (z.2.symm.trans (hq' r j i cj c b))⟩
        · rename_i cj
          obtain ⟨s, ls, c', e, x, y, y'⟩ := z
          cases place_inj ls l c' c e
          rw [ite_eq_right cj]
          exact ⟨x, y, y'⟩
      have g (j) : (if wait' j = true then (q j).headD [] else []) = if G.link (F.op r) j i then msg r j i else [] := by
        rw [hw]; split
        · rename_i c; exact (hd j c).2.1
        · rfl
      have g' (j) : (if wait' j = true then (q' j).headD [] else []) = if G.link (F.op r) j i then msg' r j i else [] := by
        rw [hw]; split
        · rename_i c; exact (hd j c).2.2
        · rfl
      have arr : Arrived F a r i := fun j c => (hd j c).1
      cases ps : F.passes r i
      · rw [halt _ h arr g ps, halt' _ h arr g' ps]
        exact ⟨fun j => one j _ _ .nil, .inr (.inl ⟨rfl, rfl⟩)⟩
      · have h1 : F.reach a (r + 1) i := ⟨h, l, ps, arr⟩
        have := ih _ h1 g (go' _ h1 g') h1 (fun j => if wait' j = true then (q j).tail else q j)
          (fun j => if wait' j = true then (q' j).tail else q' j) fun j => by
            rw [place_succ l, hw]
            split
            · exact (hr j).tail.mono fun k m m' x => by rwa [Nat.add_assoc, Nat.add_comm 1]
            · exact hr j
        exact ⟨fun j => one j _ _ (this.1 j), this.2⟩

theorem play_pair (E : Setting n) (ids) (h : List (Action n)) (hc : E.corrupt = F.corrupt)
    (hq : Queued F (sentOf h) msg) (hq' : Queued F (sentOf h) msg') (o o' : Fin n → Output) (body body' : Fin n → Proc n Output)
    (see : ∀ s i j, F.reach (sentOf h) s i → s < F.path.length → G.link (F.op s) i j = true →
      if F.corrupt j then msg s i j = msg' s i j else (msg s i j).length = (msg' s i j).length)
    (t : ∀ i, F.Honest i → Tracks F (sentOf h) msg i (o i) 0 (body i))
    (t' : ∀ i, F.Honest i → Tracks F (sentOf h) msg' i (o' i) 0 (body' i)) :
    (play E ids body h).messages = (play E ids body' h).messages ∧
      ∀ i, Ends F (sentOf h) o o' i ((play E ids body h).status i) ((play E ids body' h).status i) :=
  start_bisim E ids h (fun i _ _ _ => body i) (fun i _ _ _ => body' i) E.expand E.expand (Pair F (sentOf h) msg msg')
    (Ends F (sentOf h) o o') (fun _ => .inl ⟨rfl, rfl⟩) (fun _ => .inr (.inl ⟨rfl, rfl⟩))
    (fun c j k m x e => by simp only [Pair, ← hc, x, ite_true]; exact ⟨trivial, e⟩)
    (fun i j k m m' z => by
      unfold Pair at z
      split at z
      · obtain ⟨rfl, -⟩ := z; simp
      · obtain ⟨s, l, c, -, x, rfl, rfl⟩ := z
        rw [hc]; exact see s i j x l c)
    fun _ i hi q q' r => by
      rw [hc] at hi
      simpa [Committee.place] using pair F (sentOf h) msg msg' hq hq' o o' (t i hi) (t' i hi) hi q q' (by simpa [Committee.place] using r)
end

theorem queued {F : Full G} {a} (sb : Sub a F.sent) : Queued F a F.message := fun r c i hc l b => by
  obtain ⟨g, e⟩ := sb c i
  simp only [Full.message, Full.messageOf, hc, ite_true, Full.got, l, ← e]
  simp [List.getElem?_append_left b, List.getElem?_eq_getElem b]

/-- What a scripted member of F' sends, with the queues a for corrupt senders. -/
def sends (F F' : Full G) (a : Sent n) (r : Nat) (i j : Fin n) : Msg :=
  if F.corrupt i then (a i j).getD (G.place F.path i j r) [] else F'.message r i j

theorem queued_sends (F F' : Full G) (a) : Queued F a (sends F F' a) := fun r c i hc _ b => by
  simp [sends, hc, List.getElem?_eq_getElem b]

theorem script_tracks {F F' : Full G} {a} {i} (msg : Nat → Fin n → Fin n → Msg) (hm : ∀ r j, msg r i j = F'.message r i j)
    (op : ∀ r, F.reach a r i → F'.path[r]? = F.path[r]?)
    (ps : ∀ r, r < F.path.length → F.reach a r i → Arrived F a r i → F'.passes r i = F.passes r i) (r) (h : F.reach a r i) :
    Tracks F a msg i ⟨[], fun _ => []⟩ r (F'.script i (F'.path.drop r) r) := by
  generalize e : F'.path.drop r = ops
  induction ops generalizing r with
  | nil =>
    have := op r h
    rw [List.getElem?_eq_none (List.drop_eq_nil_iff.1 e)] at this
    exact .done (List.getElem?_eq_none_iff.1 this.symm)
  | cons o ops ih =>
    have e1 : F'.path[r]? = some o := by rw [← Nat.add_zero r, ← List.getElem?_drop, e]; rfl
    have e2 : F.path[r]? = some o := (op r h).symm.trans e1
    have l := (List.getElem?_eq_some_iff.1 e2).1
    have e3 : F.op r = o := by simp [Full.op, opAt, List.getD, e2]
    have e4 : F'.path.drop (r + 1) = ops := by rw [← List.tail_drop, e]; rfl
    refine .round l (fun j => by rw [e3, hm]) (fun j => by rw [e3]) (fun _ h1 _ => ?_) fun _ _ arr _ x => ?_
    · rw [ps r l h h1.2.2.2, h1.2.2.1, ite_eq_left rfl]; exact ih _ h1 e4
    · rw [ps r l h arr, x]; rfl

theorem body_tracks (F : Full G) (a) (msg : Nat → Fin n → Fin n → Msg) {i} (hi : F.Honest i) (hm : ∀ r j, msg r i j = F.message r i j) :
    Tracks F a msg i ⟨[], fun _ => []⟩ 0 (F.body i) :=
  script_tracks msg hm (fun _ _ => rfl) (fun _ _ _ _ => rfl) 0 hi

theorem play_tracks (E : Setting n) (ids) (h : List (Action n)) (F : Full G) (hc : E.corrupt = F.corrupt) (sb : Sub (sentOf h) F.sent)
    (R : Roles n) (o : Output) (body : Fin n → Proc n Output)
    (t : ∀ i, F.Honest i → Tracks F (sentOf h) F.message i (R.only (· = i) o) 0 (body i)) :
    play E ids body h = withOutput R o (play E ids F.body h) := by
  have := play_pair F F.message F.message E ids h hc (queued sb) (queued sb) (fun i => R.only (· = i) o) (fun _ => ⟨[], fun _ => []⟩)
    body F.body (fun _ _ _ _ _ _ => by simp) t fun i hi => body_tracks F _ _ hi fun _ _ => rfl
  refine view_ext this.1 fun i => ?_
  rcases this.2 i with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y, -⟩ <;> simp only [withOutput, x, y]

end Faest.Shamir.Lock
