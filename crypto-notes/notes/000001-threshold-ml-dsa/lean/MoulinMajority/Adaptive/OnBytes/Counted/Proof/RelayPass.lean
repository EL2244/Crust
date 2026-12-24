import Cost.Proof.StepPick
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.Port
import MoulinMajority.Counted.Proof.Programs.LawResend
import MoulinMajority.Counted.Proof.Programs.SafeBase
/-! # The relay passes moves and falls on, and keeps the owners of the runs -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Adaptive.Code (seat_size set_size)
open MoulinMajority.Counted.Programs (range_size size_tuple run_place)
open MoulinMajority.Counted.Programs.Resend (fn_size ora_size size1 size3 size4 tag_size tagged)
open MoulinMajority.Counted.Programs.Safe (asked exLe exBind exMap exPure evCode size_lit)
open scoped ENNReal
variable {G : Setup} {Z : Type} {V : Z → Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' : Code} {b b' n m m' m'' β π : ℕ} {φ φ' : Fees}
  {W : Port Z V}

/-- The party of run e, and the number of its earlier runs. -/
def rankAt (l : List (Party G)) (e : ℕ) : Option (Party G × ℕ) := l[e]?.map fun p => (p, (l.take e).count p)
def ranks (n : ℕ) : Rep (List (Party G)) := fun l w => upto n l.length (place 0 w) ∧ l.length < 2 ^ 300 ∧
  table (maybe (Cost.both seat cnt)) (rankAt l) (place 1 w) ∧ table cnt (fun p => l.count p) (place 2 w)
def owners (n : ℕ) : Rep (Owners G) := Cost.both (ranks n) (ranks n)
/-- The credit for the runs that may still come. -/
def owed (n : ℕ) (o : Owners G) : ℕ := 2 ^ 14 * (n - o.1.length + (n - o.2.length))
theorem owners_zero : owners n (([], []) : Owners G) (num 0) :=
  have : ranks n ([] : List (Party G)) (num 0) := ⟨⟨rfl, Nat.zero_le _⟩, by simp, fun _ => get_zero _, fun _ => (get_zero _).symm ▸ ⟨rfl, by decide⟩⟩
  ⟨this, this⟩
theorem common_size {r : Broadcast G} (h : common β r w) : w.size ≤ 2 ^ 41 + 2 * β := by
  obtain ⟨a, b, c, d, e, f, g, i, j, rfl, ha, hb, hc, hd, he, ⟨hf, hf'⟩, hg, hi, y, -, hj⟩ := h
  have := ha.1.2; have := hb.1.2; have := hc.1; have := hd.1; have := hg.1
  have : e.size = 8 * 64 + 2 := he ▸ fn_size r.sid
  have : f.size ≤ 2 ^ 10 := hf ▸ range_size hf'
  have := hi.1.2; have := hj.2; clear he hf
  simp only [size_tuple, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]; omega
theorem priv_size [Fair G] {p : Private G} (h : priv p w) : w.size ≤ 2 ^ 45 + 2 ^ 41 := by
  obtain ⟨a, b, c, rfl, ha, hb, rfl, hc⟩ := h
  have := ha.2; have := hb.1.1; have := hb.2.1.1; have := set_size p.spoiled
  have : b.size = b.fst.size + b.snd.size + 1 := congrArg Val.size hb.2.2
  rw [size3]; omega
theorem privE_size [Fair G] {p : Private G} (h : privE p w) : w.size ≤ 2 ^ 45 + 2 ^ 41 := by
  obtain ⟨a, b, c, rfl, ha, hb, rfl, hc⟩ := h
  have := ha.2; have := hb.1.1; have := hb.2.1.1; have := set_size p.spoiled
  have : b.size = b.fst.size + b.snd.size + 1 := congrArg Val.size hb.2.2
  rw [size3]; omega
theorem move_size [Fair G] {x : Move G} (h : moveCall β x w) :
    w.size + 91 ≤ moveFee ⟨2 ^ 46 + 2 ^ 5 * β, 0, 0, 2 ^ 29 + 2 ^ 3 * β⟩ x := by
  rcases x with ⟨j, t⟩ | _ | _ | _ | z | _ | _ | _ <;> simp only [moveFee]
  · obtain ⟨a, rfl, b⟩ := h; have := b.1.2; have := tag_size 1; have := seat_size j; rw [size3]; omega
  · obtain ⟨a, b, d, rfl, ha, hb, hd⟩ := h
    have := ha.2; have := common_size hb; have := privE_size hd; have := tag_size 2; rw [size4]; omega
  · have := tagged h.1; have := h.2.2; omega
  · obtain rfl : w = _ := h; have := tag_size 4; rw [size1]; omega
  · have := ora_size h; unfold big at this; omega
  · obtain ⟨a, b, d, rfl, ha, hb, hd⟩ := h
    have := ha.2; have := common_size hb; have := priv_size hd; have := tag_size 6; rw [size4]; omega
  · obtain ⟨a, b, d, rfl, ha, hb, hd⟩ := h
    have := ha.2; have := hb.2; have := hd.2; have := tag_size 7; rw [size4]; omega
  · obtain rfl : w = _ := h; have := tag_size 5; rw [size1]; omega
theorem rankAt_add (l : List (Party G)) (p : Party G) : rankAt (l ++ [p]) = update (rankAt l) l.length (some (p, l.count p)) := by
  funext e
  rcases lt_trichotomy e l.length with h | rfl | h
  · rw [update_of_ne h.ne, rankAt, rankAt, List.getElem?_append_left h, List.take_append_of_le_length h.le]
  · simp [rankAt]
  · rw [update_of_ne h.ne', rankAt, rankAt, List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none h.le]; rfl
theorem count_add (l : List (Party G)) (p : Party G) : (fun q => (l ++ [p]).count q) = update (fun q => l.count q) p (l.count p + 1) := by
  funext q; by_cases e : q = p
  · subst e; simp
  · rw [update_of_ne e]; simp [List.count_append, Ne.symm e]
theorem rank_made : Made 200 fun g => ∀ (G : Setup) E n (l : List (Party G)) p w u, ranks n l w → seat p u → l.length < n → l.length + 1 < 2 ^ 300 →
    Ev E (pair w u) (l ++ [p]) (ranks n) g (2 ^ 12 + 2 ^ 11) := by
  apply Exists.intro; refine ⟨fun G E n l p w u h h' e e' => ?_, ?_⟩
  · have H : Ev E (pair w u) l (ranks n) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have L : Ev E (pair w u) l.length cnt _ _ := H.place 0 fun _ g => sized_num.2 ⟨g.1.1, size_lt.2 g.2.1⟩
    have T := H.place 1 (y := rankAt l) fun _ g => g.2.2.1
    have C := H.place 2 (y := fun q => l.count q) fun _ g => g.2.2.2
    have P : Ev E (pair w u) p seat _ _ := ev_snd h'
    have K : Ev E (pair w u) (l.count p) cnt _ _ := C.op (k := 514) .get P fun _ _ g g' => ⟨g'.1 ▸ g p, Nat.mul_le_mul_left 2 g'.2⟩
    have A : Ev E (pair w u) (l.length + 1) _ _ _ := inferInstance
    have B : Ev E (pair w u) (update (rankAt l) l.length (some (p, l.count p))) (table (maybe (Cost.both seat cnt))) _ _ := inferInstance
    have := l.count_le_length (a := p)
    have K' : Ev E (pair w u) (l.count p + 1) cnt _ _ := (inferInstance : Ev E _ (l.count p + 1) _ _ _).as fun _ g =>
      sized_num.2 ⟨g.1, size_lt.2 (by omega)⟩
    have D : Ev E (pair w u) (update (fun q => l.count q) p (l.count p + 1)) (table cnt) _ _ := inferInstance
    refine ((A.two (B.two (D.two (inferInstance : Ev E _ (0 : ℕ) _ _ _)))).as ?_).le (by decide +kernel)
    rintro _ ⟨_, _, rfl, a, _, _, rfl, b, _, _, rfl, d, -⟩
    exact ⟨⟨a.1.trans (by simp [code]), by simpa using e⟩, by simpa using e', rankAt_add l p ▸ b, count_add l p ▸ d⟩
  · exact Sized.out.trans (by decide +kernel)
theorem fill_made : Made 300 fun g => ∀ (G : Setup) E n (l : List (Party G)) p (a : ℕ) w u x, ranks n l w → seat p u → cnt a x → a ≤ n →
    Ev E (pair (pair w u) x) (l ++ .replicate (a - l.length) p) (ranks n) g (2 ^ 13 * (a - l.length) + 2 ^ 10) := by
  apply Exists.intro; refine ⟨fun G E n l p a w u x h h' h'' e => ?_, ?_⟩
  · have H : Ev E (pair (pair w u) x) l (ranks n) (.comp .fst .fst) 3 := ⟨_, _, rfl, h, le_rfl⟩
    have L : Ev E (pair (pair w u) x) l.length cnt _ _ := H.place 0 fun _ g => sized_num.2 ⟨g.1.1, size_lt.2 g.2.1⟩
    have A : Ev E (pair (pair w u) x) a cnt _ _ := ev_snd h''
    have a300 : a < 2 ^ 300 := size_lt.1 (sized_num.1 h'').2
    have s : (a - l.length).size ≤ 300 := Nat.size_le.2 (by omega)
    refine (Ev.upToBy (N := a - l.length) (m := 2 ^ 12 + 2 ^ 11 + 20)
      (c := .comp rank_made.code (.pair .snd (.comp .snd (.comp .fst (.comp .fst .fst))))) (fun i s => ranks n (l ++ .replicate i p) s)
      ((inferInstance : Ev E _ (a - l.length) _ _ _).upto le_rfl) H (fun _ g => by simpa using g) (fun i lt s g => ?_) fun _ => id).le ?_
    · exact ((evAfter (k := 9)
        (rank_made.spec G E n _ p s u g h' (by simp; omega) (by simp; omega)) rfl).as
        fun _ g => by rwa [List.replicate_succ', ← List.append_assoc]).le (by omega)
    · have := Nat.mul_le_mul_left (a - l.length) (show 2 ^ 12 + 2 ^ 11 + 20 + 2 * (a - l.length).size + 17 ≤ 2 ^ 13 by omega)
      omega
  · exact Sized.out.trans (by decide +kernel)
/-- The owners, once the party and the two counts of runs are known. -/
def grown (o : Owners G) (z : Option (Party G × ℕ × ℕ)) : Owners G :=
  z.elim o fun z => (o.1 ++ .replicate (z.2.1 - o.1.length) z.1, o.2 ++ .replicate (z.2.2 - o.2.length) z.1)
def counted (n : ℕ) : Rep ℕ := fun a w => cnt a w ∧ a ≤ n
theorem grown_made : Made 800 fun g => ∀ (G : Setup) E n (o : Owners G) z w u, owners n o w →
    maybe (Cost.both seat (Cost.both (counted n) (counted n))) z u →
    ∃ m, Ev E (pair w u) (grown o z) (owners n) g m ∧ m + owed n (grown o z) ≤ 2 ^ 12 + owed n o := by
  refine ⟨.ite .snd (.pair (.comp fill_made.code (.pair (.pair (.comp .fst .fst) (.comp (placeCode 1) .snd)) (.comp (placeCode 2) .snd)))
    (.comp fill_made.code (.pair (.pair (.comp .snd .fst) (.comp (placeCode 1) .snd)) (.comp .snd (.comp .snd (.comp .snd .snd)))))) .fst,
    fun G E n o z w u h h' => ?_, Sized.out.trans (by decide +kernel)⟩
  rcases z with _ | ⟨p, a, a'⟩
  · obtain rfl : u = num 0 := h'
    exact ⟨3, ⟨_, _, run_else (m := 1) (n := 1) rfl rfl, h, le_rfl⟩, by simp only [grown, Option.elim]; omega⟩
  · obtain ⟨e, s, t, t'⟩ := h'
    have A := evAfter (v := pair w u) (k := 17) (c' := .pair (.pair (.comp .fst .fst) (.comp (placeCode 1) .snd)) (.comp (placeCode 2) .snd))
      (fill_made.spec G E n o.1 p a _ _ _ h.1 s t.1 t.2) rfl
    have B := evAfter (v := pair w u) (k := 17)
      (c' := .pair (.pair (.comp .snd .fst) (.comp (placeCode 1) .snd)) (.comp .snd (.comp .snd (.comp .snd .snd))))
      (fill_made.spec G E n o.2 p a' _ _ _ h.2 s t'.1 t'.2) rfl
    refine ⟨_, (ev_snd (v := w) (r := fun _ y => y = u) (x := ()) rfl).branch (p := True) (m'' := 0)
      (fun _ g => ⟨fun q => ?_, fun q => (q trivial).elim⟩) (fun _ => (A.two B).as fun _ ⟨_, _, q, g, g'⟩ => q ▸ ⟨g, g'⟩) fun q => (q trivial).elim, ?_⟩
    · rw [g.symm.trans q] at e; cases e
    · have := h.1.1.2; have := h.2.1.2; have := t.2; have := t'.2
      simp only [grown, Option.elim, owed, List.length_append, List.length_replicate] at *; omega

/-- A call of the game below. -/
def below (x : Act G) : Prog (Act G ⊕ Z) (Two Act.Reply V) x.Reply := .ask (.inl x) .ret
abbrev sendCode (c : Code) : Code := .comp .ask (.pair (.num 0) c)
theorem ex_act {x : Act G} (h : Ev E v () (fun _ u => (actPort β φ b).call x (.inl u) ∧ u.size ≤ n) c m) :
    Cost.Ex E δ (asking (actPort β φ b) W) v (below x) ((actPort β φ b).reply x) (sendCode c) (m + n + (actPort β φ b).fee x + 6) :=
  exLe (asked (J := asking (actPort β φ b) W) (x := .inl x) (s := n + 2) (f := (actPort β φ b).fee x) (y := ())
    (r := fun _ y => y.fst = num 0 ∧ y = pair y.fst y.snd ∧ (actPort β φ b).call x (.inl y.snd) ∧ y.snd.size ≤ n)
    (h.tag 0 fun _ g => ⟨rfl, rfl, g⟩) fun y g => ⟨⟨y.snd, congrArg _ (g.1 ▸ g.2.1), g.2.2.1⟩, by
      have := g.2.2.2; rw [g.2.1, g.1]; simp only [Val.size, Nat.size_zero]; omega, le_rfl⟩) (by simp only [Nat.size_zero]; omega)
def Sent (β : ℕ) (x : Move G) (u : Val) : Prop := moveCall β x u ∧ (u.fst = num 0 ↔ x.isOra)
abbrev bits (β : ℕ) : Move G → ℕ := moveFee ⟨2 ^ 46 + 2 ^ 5 * β, 0, 0, 2 ^ 29 + 2 ^ 3 * β⟩
theorem ex_move [Fair G] {x : Move G} (h : Ev E v () (fun _ => Sent β x) c m) : Cost.Ex E δ (asking (actPort β φ b) W) v (below (.move x))
    (fun r w => moveReply x r w ∧ tally b x r) (sendCode c) (m + bits β x + moveFee φ x) :=
  have : ∀ u, Sent β x u → u.size + 91 ≤ bits β x := fun u g => move_size g.1
  exLe (ex_act (x := .move x) (n := bits β x - 91) (h.as fun u g => ⟨⟨u, rfl, g⟩, by have := this u g; omega⟩)) (by
    obtain ⟨u, -, -, g, -⟩ := h.out
    have := this u g
    change _ + _ + moveFee φ x + 6 ≤ _; omega)
variable {x : Move G} {o : Owners G}
abbrev lookCode (i : ℕ) : Code := sendCode (.pair (.num i) (.num 0))
theorem ex_look (i : ℕ) (e : moveCall β x (tuple [num i])) (n : ¬ x.isOra) (l : i ≠ 0 ∧ i < 8 := by decide) :
    Cost.Ex E δ (asking (actPort β φ b) W) v (below (.move x)) (fun r w => moveReply x r w ∧ tally b x r) (lookCode i) (moveFee φ x + 20) :=
  have : i.size ≤ 3 := Nat.size_le.2 l.2
  exLe (ex_act (x := .move x) (n := 6) (m := 6) ⟨_, i.size + 1 + 1 + 1, rfl, ⟨⟨_, rfl, e, iff_of_false (fun e => l.1 (num.inj e)) n⟩,
    by change i.size + 1 + 1 + 1 ≤ _; omega⟩, by omega⟩) (by change _ + moveFee φ x + _ ≤ _; omega)
/-- The two counts of runs, for the party p. -/
def looks (p : Party G) : Prog (Act G ⊕ Z) (Two Act.Reply V) (Option (Party G × ℕ × ℕ)) :=
  below (.move .look) >>= fun a => (fun a' => some (p, a.2, a'.2.1.length)) <$> below (.move (.online .look))
abbrev looksCode : Code := .comp (.comp (.pair (.num 1) (.pair (.comp .snd (.comp .fst .fst)) (.pair (.comp .snd .fst) (.comp .fst .snd))))
  (.pair .id (lookCode 5))) (.pair .id (lookCode 4))
theorem ex_looks {p : Party G} {u : Val} (h : seat p u) : Cost.Ex E δ (asking (actPort β φ b) W) (pair v u) (looks p)
    (maybe (Cost.both seat (Cost.both (counted (b / 2 ^ 38)) (counted (b / 2 ^ 38))))) looksCode (2 * φ.ora + 100) := by
  have le {a : ℕ} (e : 2 ^ 38 * a ≤ b) : a ≤ b / 2 ^ 38 := (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
  refine exLe (exBind (ex_look (x := .look) 4 rfl nofun) fun a => exMap (m := 16) (ex_look (x := .online .look) 5 rfl nofun) fun a' => ?_)
    (by simp only [moveFee]; omega)
  obtain ⟨_, _, _, _, _, e, g, -⟩ := a'.ok.1
  exact ⟨_, _, rfl, ⟨rfl, h, ⟨a.ok.1, le a.ok.2⟩, (e ▸ g : cnt _ a'.w.fst), le a'.ok.2⟩, by simp⟩
variable [Fair G]
theorem ex_keep (h : Ev E (pair v w) () (fun _ => Sent β x) c m) (g : owners n o w) : Cost.Ex E δ (asking (actPort β φ b) W) (pair v w)
    ((passOn x none o).via fun y => .ask (.inl y) .ret) (Cost.both (moveReply x) fun o' u => owners n o' u ∧ o' = o) (.pair (sendCode c) .snd)
    (m + bits β x + moveFee φ x + 2) :=
  ⟨(ex_move h).out.map (·, o) _ fun _ _ _ e => ⟨⟨e.1.1, g, rfl⟩, by have := e.2; simp only; omega⟩⟩
abbrev onCode (c c' : Code) : Code := .comp (.pair (.comp .fst .snd) (.comp grown_made.code (.pair (.comp .snd .fst) (.comp .snd .snd))))
  (.pair .id (.pair (sendCode c) (orElse c' looksCode (.num 0))))
theorem sim_on {j : Option (Party G)} (h : Ev E (pair v w) () (fun _ => Sent β x) c m) (h' : Ev E (pair v w) j (maybe seat) c' m')
    (g : owners (b / 2 ^ 38) o w) : Sim δ (asking (actPort β φ b) W) (fun y (z : Val × ℕ) g => moveReply x y.1 z.1.fst ∧ owners (b / 2 ^ 38) y.2 z.1.snd ∧
      z.2 + g + owed (b / 2 ^ 38) y.2 ≤ m + m' + bits β x + moveFee φ x + 2 * φ.ora + 2 ^ 13 + owed (b / 2 ^ 38) o)
      ((passOn x j o).via fun y => .ask (.inl y) .ret) (run E (onCode c c') (pair v w)) := by
  let q : Option (Party G) → Prog (Act G ⊕ Z) (Two Act.Reply V) _ := fun j => j.elim (pure none) looks
  have A := Ex.caseOption (δ := δ) (J := asking (actPort β φ b) W) q h' (exPure evNone) fun z => ex_looks z.ok
  have B : Cost.Ex E δ (asking (actPort β φ b) W) (pair v w) (below (.move x) >>= fun y => (y, ·) <$> q j)
      (Cost.both (moveReply x) (maybe (Cost.both seat (Cost.both (counted (b / 2 ^ 38)) (counted (b / 2 ^ 38))))))
      (.pair (sendCode c) (orElse c' looksCode (.num 0))) (m + m' + bits β x + moveFee φ x + 2 * φ.ora + 200) :=
    ⟨(ex_move h).out.bind fun _ _ _ e => A.out.map _ _ fun _ _ _ e' => ⟨⟨e.1.1, e'.1⟩, by have := e.2; have := e'.2; simp only at *; omega⟩⟩
  rw [show ((passOn x j o).via fun y => .ask (.inl y) .ret) = (below (V := V) (.move x) >>= fun y => (y, ·) <$> q j).bind
    fun r => .ret (r.1, grown o r.2) by cases j <;> rfl]
  refine Sim.next B fun r u i f e l => ?_
  obtain ⟨s, G₁, l'⟩ := grown_made.spec G E _ o r.2 w _ g e.2
  obtain ⟨y, t, e₁, e₂, e₃⟩ := ((show Ev E (pair (pair v w) u) r.1 (moveReply x) (.comp .fst .snd) 3 from ⟨_, _, rfl, e.1, le_rfl⟩).two
    (evAfter (k := 7) (c' := .pair (.comp .snd .fst) (.comp .snd .snd)) G₁ rfl)).out
  obtain ⟨_, _, rfl, p, p'⟩ := e₂
  rw [e₁]; exact .ret ⟨p, p', by simp only; omega⟩
omit [Fair G] in
theorem rank_read {γ A : Type} [Zero A] (l : List (Party G)) (j : Party G) (y : List γ) (g : γ → A) (e : ℕ) :
    (if l[e]? = some j then y[(l.take e).count j]? else none).elim 0 g = (((rankAt l e).filter (·.1 = j)).bind fun z => y[z.2]?.map g).getD 0 := by
  unfold rankAt
  rcases l[e]? with _ | p
  · simp
  · by_cases q : p = j
    · subst q; simp only [Option.map_some, Option.filter, decide_true, if_true, Option.bind_some]; cases y[(l.take e).count p]? <;> rfl
    · simp [q, Option.filter]
abbrev heldCode : Code := .pair (.comp (placeCode 0) .snd) (.pair (.comp (placeCode 1) .snd) (.pair (.comp (placeCode 2) .snd)
  (.pair (.comp (placeCode 3) .snd) (.pair (.comp (placeCode 1) (.comp .fst (.comp .snd (.comp .fst .fst))))
    (.pair (.comp (placeCode 1) (.comp .snd (.comp .snd (.comp .fst .fst)))) (.num 0))))))
abbrev fallCode : Code :=
  .comp (.pair (onSome .snd (quote (tuple [num 0, num 0, num 0, pair (num 0) (num 0)])) heldCode) (.comp .snd .fst)) (.pair .id (sendCode .fst))
theorem ex_fall {j : Party G} (l : b ≤ b') (l' : 3 ≤ b') (g : owners n o w) : Cost.Ex E δ (asking (actPort β φ b) W) (pair (code (10, j)) w)
    ((StepCall.pass (.fall j) o).via fun y => .ask (.inl y) .ret) (Cost.both (heldAt b' true j) fun o' u => owners n o' u ∧ o' = o) fallCode
    (φ.move + 2 ^ 10) := by
  have := seat_size j; have := tag_size 10
  have z {γ : Type} {r : Rep γ} : table (maybe r) (fun _ : ℕ => none) (num 0) := fun _ => get_zero _
  refine exLe (exMap (g := fun y : Option (Shown G) => (y.elim {} (heldOf o j), o)) (m := 120) (ex_act (x := .fall j) (n := 300) (m := 1)
    ⟨_, _, rfl, ⟨⟨_, rfl, rfl, iff_of_false nofun nofun⟩, by change (num 10).size + (code j).size + 1 ≤ _; omega⟩, le_rfl⟩) fun y => ?_)
    (by change _ + φ.move + _ + _ + _ ≤ _; omega)
  refine (((Ev.caseOption (r' := heldAt b' true j) (m' := 20) (m'' := 80) (c'' := heldCode) (fun y : Option (Shown G) => y.elim {} (heldOf o j)) (ev_snd y.ok)
    ⟨_, _, run_quote E _ (tuple [num 0, num 0, num 0, pair (num 0) (num 0)]), ⟨⟨rfl, l'⟩, fun _ => ⟨fun _ _ => get_zero _, ⟨_, _, z, z, fun _ => rfl⟩, _, _, z, z, fun _ => rfl⟩⟩, by decide⟩
    fun x => ⟨tuple [place 0 x.w, place 1 x.w, place 2 x.w, place 3 x.w, place 1 w.fst, place 1 w.snd], 53, rfl, ⟨⟨x.ok.2.2.2.1, x.ok.2.2.2.2.trans l⟩, fun _ => ⟨x.ok.1, ⟨_, _, g.1.2.2.1, x.ok.2.1, rank_read _ _ _ _⟩,
      _, _, g.2.2.2.1, x.ok.2.2.1, rank_read _ _ _ _⟩⟩, by decide⟩).two
    (Ev.soFar (s := fun o' u => owners n o' u ∧ o' = o) ⟨g, rfl⟩)).as fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨p, p'⟩).le (by decide)
omit [Fair G]
abbrev ownerCode (c : Code) : Code := onSome (ap .get (.comp (placeCode 1) (.comp c .snd)) (.comp (placeCode 1) .fst)) (.num 0)
  (.pair (.num 1) (.comp .fst .snd))
theorem ev_owner {l : List (Party G)} {i : ℕ} (h : Ev E w l (ranks n) c 1) (h' : cnt i (place 1 v)) :
    Ev E (pair v w) l[i]? (maybe seat) (ownerCode c) 700 := by
  have T := (evAfter (v := pair v w) (c' := .snd) h rfl).place 1 (y := rankAt l) fun _ g => g.2.2.1
  have I : Ev E (pair v w) i cnt (.comp (placeCode 1) .fst) 5 := ⟨_, _, rfl, h', le_rfl⟩
  have A : Ev E (pair v w) (rankAt l i) (maybe (Cost.both seat cnt)) _ _ :=
    T.op (k := 602) .get I fun _ _ g g' => ⟨g'.1 ▸ g i, Nat.mul_le_mul_left 2 g'.2⟩
  rw [show l[i]? = (rankAt l i).map (·.1) by unfold rankAt; cases l[i]? <;> rfl]
  refine (Ev.caseOption (r' := maybe seat) (m'' := 6) (c'' := .pair (.num 1) (.comp .fst .snd)) (Option.map (·.1)) A evNone
    fun z => ⟨_, 6, rfl, ⟨rfl, z.ok.1⟩, le_rfl⟩).le ?_
  decide
abbrev retag (i : ℕ) : Code := .pair (.num i) (.comp .snd .fst)
abbrev keepCode (c : Code) : Code := .pair (sendCode c) .snd
def codes : List Code := [keepCode .fst, onCode .fst (.pair (.num 1) (.comp (placeCode 1) .fst)), .id, keepCode .fst, keepCode .fst, keepCode .fst,
  keepCode .fst, onCode .fst (ownerCode .snd), onCode (.pair (.num 2) (.pair (.comp (placeCode 1) .fst) (.pair (.comp (placeCode 2) .fst)
    (.pair (.comp (placeCode 3) .fst) (.num 0))))) (ownerCode .fst), keepCode (retag 6), fallCode]
variable (k : Kit G)
theorem pass_made : Made (2 ^ 14) fun g => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ (φ φ' : Fees) b b' (Z : Type) (V : Z → Type) (W : Port Z V)
    (x : StepCall G) v (o : Owners G) w, b ≤ b' → 3 ≤ b' → 2 ^ 47 + 64 * β + φ.move + 2 * φ.ora ≤ φ'.move → 2 ^ 30 + 16 * β + φ.ora ≤ φ'.ora →
    bareCall β true x v → (v.fst = num 0 ↔ Beneath.isOra (.inl x : StepCall G ⊕ SecretCall G)) → owners (b / 2 ^ 38) o w →
    Sim δ (asking (actPort β φ b) W) (fun y (z : Val × ℕ) g => bareReply b' true x y.1 z.1.fst ∧ owners (b / 2 ^ 38) y.2 z.1.snd ∧
      z.2 + g + owed (b / 2 ^ 38) y.2 + 2 ^ 12 ≤ (beneathPort β φ' b' true).fee (.inl x) + owed (b / 2 ^ 38) o)
      ((x.pass o).via fun y => .ask (.inl y) .ret) (run E g (pair v w)) := by
  refine ⟨Cost.pick (.comp .fst .fst) codes 0, fun E β π _ δ φ φ' b b' Z V W x v o w l l' f f' hv e g => ?_, ?_⟩
  swap; · unfold codes; exact Sized.out.trans (by decide +kernel)
  have pick (i : ℕ) {c : Code} {P : x.Reply × Owners G → Val × ℕ → ℕ → Prop} (e₁ : v.fst = num i) (e₂ : codes[i]? = some c)
      (H : Sim δ (asking (actPort β φ b) W) P ((x.pass o).via fun y => .ask (.inl y) .ret) (run E c (pair v w))) {P'}
      (more : ∀ a y g d, d ≤ 300 → P a y g → P' a (y.1, y.2 + d) g) (hi : i < 11 := by decide) :
      Sim δ (asking (actPort β φ b) W) P' ((x.pass o).via fun y => .ask (.inl y) .ret) (run E (Cost.pick (.comp .fst .fst) codes 0) (pair v w)) :=
    H.picked (m := 3) (congrArg (fun w => Prog.ret (w, 3)) e₁) e₂ fun a y g d hd => more a y g d (hd.trans (by interval_cases i <;> decide))
  have V₁ {y : Move G} (h : Sent β y v) : Ev E (pair v w) () (fun _ => Sent β y) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
  have F : Ev E w o.1 (ranks (b / 2 ^ 38)) .fst 1 := ⟨_, _, rfl, g.1, le_rfl⟩
  have S : Ev E w o.2 (ranks (b / 2 ^ 38)) .snd 1 := ⟨_, _, rfl, g.2, le_rfl⟩
  rcases x with (⟨j, t⟩ | _ | _ | _ | z | _ | _ | _) | ⟨c, r, p, d, y⟩ | ⟨c, r, p⟩ | j
  rotate_left 8
  · obtain ⟨_, _, _, _, _, rfl, h₁, h₂, h₃, -⟩ := hv
    refine pick 8 rfl rfl (sim_on (x := .reply c r p) (m := 30) ⟨_, 29, rfl, ⟨⟨_, _, _, rfl, h₁, h₂, h₃⟩, iff_of_false nofun nofun⟩, by decide⟩
      (ev_owner F h₁) g) fun _ _ _ _ _ q => ⟨q.1, q.2.1, ?_⟩
    have := q.2.2; change _ ≤ φ'.move + _; simp only [bits, moveFee] at *; omega
  · obtain ⟨_, _, _, rfl, h⟩ := hv
    refine pick 9 rfl rfl (ex_keep (x := .online (.next c r p)) (m := 8) ⟨_, 8, rfl, ⟨⟨_, _, _, rfl, h⟩, iff_of_false nofun nofun⟩, le_rfl⟩ g).out
      fun _ _ _ _ _ q => ⟨q.1.1, q.1.2.1, ?_⟩
    have := q.2; rw [q.1.2.2]; change _ ≤ φ'.move + _; simp only [bits, moveFee] at *; omega
  · obtain rfl : v = _ := hv
    refine pick 10 rfl rfl (ex_fall l l' g).out fun _ _ _ _ _ q => ⟨q.1.1, q.1.2.1, ?_⟩
    have := q.2; rw [q.1.2.2]; change _ ≤ φ'.move + _; simp only at *; omega
  case move.reply => exact (hv.2 rfl).elim
  case move.start =>
    obtain ⟨a, rfl, -⟩ := id hv.1
    refine pick 1 rfl rfl (sim_on (j := some j) (m' := 8) (V₁ ⟨hv.1, e⟩) ⟨_, _, rfl, ⟨rfl, rfl, seat_size j⟩, le_rfl⟩ g) fun _ _ _ _ _ q => ⟨q.1, q.2.1, ?_⟩
    have := q.2.2; change _ ≤ φ'.move + _; simp only [bits, moveFee] at *; omega
  case move.online.sign =>
    obtain ⟨a, _, _, rfl, h, -⟩ := id hv.1
    refine pick 7 rfl rfl (sim_on (V₁ ⟨hv.1, e⟩) (ev_owner S h) g) fun _ _ _ _ _ q => ⟨q.1, q.2.1, ?_⟩
    have := q.2.2; change _ ≤ φ'.move + _; simp only [bits, moveFee] at *; omega
  all_goals
    obtain ⟨i, e₁, e₂, hi⟩ : ∃ i, v.fst = num i ∧ codes[i]? = some (keepCode .fst) ∧ i < 11 := by
      first | exact ⟨_, hv.1.1, rfl, by decide⟩ | exact ⟨_, hv.1 ▸ rfl, rfl, by decide⟩ |
        (obtain ⟨_, _, _, rfl, -⟩ := hv.1; exact ⟨_, rfl, rfl, by decide⟩)
    refine pick i e₁ e₂ (ex_keep (V₁ ⟨hv.1, e⟩) g).out (fun _ _ _ _ _ q => ⟨q.1.1, q.1.2.1, ?_⟩) hi
    have := q.2; rw [q.1.2.2]; simp only [beneathPort, MoulinMajority.Counted.Programs.port, bits, moveFee] at *; omega
theorem send_made : Made 16 fun g => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (φ φ' : Fees) b (Z : Type) (V : Z → Type) (W : Port Z V) z v,
    2 ^ 30 + 16 * β + φ.ora ≤ φ'.ora → oraCall β z v → Cost.Ex E 0 (asking (actPort (G := G) β φ b) W) v
      (call (.inl (.move (.online (.ora z))))) (oraReply z) g (φ'.ora - 2 ^ 12) :=
  ⟨sendCode .id, fun _ _ _ _ _ _ _ _ _ _ z _ f h => (ex_move (x := .online (.ora z)) (ev_id ⟨h, iff_of_true h.1 rfl⟩)).mono (fun _ _ g => g.1)
    (by simp only [bits, moveFee]; omega), by decide⟩
end MoulinMajority.Adaptive.OnBytes.Code.Relay
