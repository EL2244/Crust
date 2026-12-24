import MoulinHelped.Counted.Proof.Programs.WireTask
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs.Wire
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' β π : ℕ} {l : Link G} {s : Wires G}

theorem evPush [Lends E G k β π] (g : Grown j s) (hj : j < 2 ^ 290) (n : l.n ≤ j + 18) (e : l.nonce ≠ [] ∧ Waved l) (h : Ev E v (s, l) (_root_.Cost.both (held k β) (wl β)) c m) :
    Ev E v { s with links := s.links ++ [l] } (ready k β (j + 1) s.links.length l) (.comp (push_makes k).code c)
      (m + Poly.pure ⟨2 ^ 13, 0, 0, 0, 0, 0, 0, 0⟩ β π + 1) := by
  refine ((push_makes k).call (x := (s, l)) (evSuch (by have := g.1; simp only; omega) h)).as fun _ u =>
    ⟨⟨u, by simpa using g.1, fun y m => ?_, g.2.2.trans (Nat.le_succ _)⟩, by simp⟩
  rcases List.mem_append.1 m with m | m
  exacts [⟨(g.2.1 y m).1.trans (by omega), (g.2.1 y m).2⟩, List.mem_singleton.1 m ▸ ⟨n, e⟩]
instance {x : Message G} [h : Ev E v x body c m] : Ev E v (Response.sent x) said (.pair (.num 1) c) (m + 3) :=
  (h.tag 1 fun _ u => ⟨rfl, u⟩).le (by simp; omega)
instance : Ev E v (fun _ => ([], 0) : Party G → Bytes × ℕ) sentTo (.num 0) 1 := Ev.blank
instance : Ev E v (0 : Party G → ℕ) (fits (2 ^ 20) (table cnt)) (.num 0) 1 := ⟨_, _, rfl, ⟨fun _ => by rw [get_zero]; exact ⟨rfl, by decide⟩, by decide⟩, le_rfl⟩
instance : Ev E v (∅ : Finset ℕ) picked (.num 0) 1 := ⟨_, _, rfl, ⟨by simp [code], by simp⟩, le_rfl⟩
instance (priority := 950) : Ev E v (0 : ℕ) cnt (.num 0) 1 := ⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩
instance (priority := 950) : Ev E v ([] : Bytes) dig (.num 1) 2 := ⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩
def keyAt (s : Wires G) (i : Party G) : Bytes := (((datas s.committees (G.committee i)).getD []).drop (4 + 1568 * (G.point i - 1))).take 1568
def wrapping (k : Kit G) (i : Party G) (key : Bytes) : W G (Party G × Bytes × ℕ) := need' (k.K.key key) >>= fun _ =>
  down (.sec (.enc (if i ∈ G.corrupt then .inr key else .inl (k.host i)))) >>= fun o => o.elim failure fun y => pure (i, y)
def pushed (s : Wires G) (b : Message G) (l : Link G) : W G Bytes :=
  modify (fun s => { s with links := s.links ++ [l] }) >>= fun _ => l.put s.links.length (.sent b)
def launch (k : Kit G) (s : Wires G) (l : Link G) (b : Message G) : W G Bytes :=
  down (.sec .source) >>= fun _ =>
  ((l.fields.filter fun f => l.party ∈ f.senders l.task).flatMap fun f => f.targets l.task l.party).mapM (fun i => wrapping k i (keyAt s i)) >>= fun sent =>
  (if l.task.attempts = 0 then down (.sec .source) else pure ()) >>= fun _ => down (.sec .nonce) >>= fun nonce =>
  (List.range (if l.party ∈ l.task.rounders then l.task.candidates else 0)).mapM (fun _ => down (.sec .seed)) >>= fun seeds =>
  pushed s b { l with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }
def begun (k : Kit G) (s : Wires G) (j : Party G) (p : List Bytes) (x : Task G × (Party G → ℕ)) : W G Bytes :=
  need' (p.getD 0 [] = text "moulin-h-1") >>= fun _ => down .count >>= fun c => down (.start j x.1) >>= fun y =>
    (sentOf y).elim failure fun b => launch k s { party := j, task := x.1, parts := p, runBelow := .inl c, first := c, keys := x.2 } b
def few (d : Bytes) : Option (List Bytes) := (decodeParts d).filter fun l => l.length ≤ 9
def launched (k : Kit G) (s : Wires G) (l : Link G) (b : Message G) : W G Bytes := do
    down (.sec .source)
    let sent ← ((l.fields.filter (l.party ∈ ·.senders l.task)).flatMap (·.targets l.task l.party)).mapM fun i => do
      let key := ((s.committees.lookup (G.committee i)).elim [] (·.1) |>.drop (4 + 1568 * (G.point i - 1))).take 1568
      need' (k.K.key key)
      let some y ← down (.sec (.enc (if i ∈ G.corrupt then .inr key else .inl (k.host i)))) | failure
      pure (i, y)
    if l.task.attempts = 0 then down (.sec .source)
    let nonce ← down (.sec .nonce)
    let seeds ← (List.range (if l.party ∈ l.task.rounders then l.task.candidates else 0)).mapM fun _ => down (.sec .seed)
    let l := { l with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }
    modify fun s => { s with links := s.links ++ [l] }
    l.put s.links.length (.sent b)
theorem launch_eq (l : Link G) (b : Message G) : launch k s l b = launched k s l b := by
  unfold launch launched
  refine congrArg _ (funext fun _ => congrArg₂ _ (congrArg₂ _ (funext fun i => ?_) rfl) (funext fun _ => by split_ifs <;> rfl))
  have : keyAt s i = (((s.committees.lookup (G.committee i)).elim [] (·.1)).drop (4 + 1568 * (G.point i - 1))).take 1568 := by
    unfold keyAt datas; cases s.committees.lookup (G.committee i) <;> rfl
  rw [this]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun o => by cases o <;> rfl))
theorem opening_eq (j : Party G) (d : Bytes) : startRun k j d = MonadState.get >>= fun s => (few d).elim failure fun p =>
    if 6 ≤ p.length ∧ (p.getD 1 []).length = 1 ∧ (p.getD 2 []).length = 1 then (homes s.committees (p.getD 3 [])).elim failure fun ρ =>
      named' s j p ρ (chosen ρ (p.getD 4 [])) >>= begun k s j p else failure := by
  unfold startRun few
  refine congrArg _ (funext fun s => ?_)
  rcases decodeParts d with _ | p; · rfl
  have none' {P : Prop} {i : Decidable P} {A : List Bytes → W G Bytes} (h : A p = failure) :
      (failure : W G Bytes) = (Option.filter (fun l => decide (l.length ≤ 9)) (some p)).elim failure A := by
    simp only [Option.filter]; split_ifs; exacts [h.symm, rfl]
  split
  swap
  · rename_i no
    refine none' (P := True) (i := inferInstance) (if_neg fun ⟨g, g1, g2⟩ => ?_)
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, _ | ⟨h, r⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at g <;> try omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 g1; obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 g2
    exact no _ _ _ _ _ _ _ rfl
  rename_i version kind K roster seats name more e
  cases e
  refine Eq.trans (b := (homes s.committees roster).elim failure fun ρ =>
    named' s j (version :: [kind] :: [K] :: roster :: seats :: name :: more) ρ (chosen ρ seats) >>=
      begun k s j (version :: [kind] :: [K] :: roster :: seats :: name :: more)) ?_ ?_
  · extract_lets home pts J
    have hJ : begun k s j (version :: [kind] :: [K] :: roster :: seats :: name :: more) = J := by
      funext ⟨t, keys⟩
      refine congrArg _ (funext fun _ => congrArg _ (funext fun c => congrArg _ (funext fun y => ?_)))
      cases y <;> first | exact launch_eq .. | rfl
    rw [hJ]; clear hJ; clear_value J
    rw [show home roster = homes s.committees roster from rfl]
    rcases homes s.committees roster with _ | ρ; · rfl
    simp -zeta only [Option.elim]
    extract_lets S numbers held
    rw [show chosen ρ seats = S from rfl]
    have e : held.map (·.2.2) = heldOf s j S name ρ := held_eq S name ρ
    have e' : numbers = points S := rfl
    have e'' : pts = spotsOf := rfl
    clear_value numbers held S pts; subst e' e''
    simp only [named', rises, List.getD_cons_succ, List.getD_cons_zero, ← e, List.length_cons, Fin.val_eq_zero_iff, home]
    clear e none'
    split
    · rename_i h; simp [h]
    · rename_i h; simp [h]
    · rename_i h; simp [h]
    · rename_i h; simp only [h, List.length_cons, List.length_nil, List.getD_cons_succ, List.getD_cons_zero]
      unfold homes; cases Option.map _ (List.find? _ s.committees) <;> simp
    · rename_i m o _ _ _ h1 h2 h4 h3
      rw [if_neg fun g => h1 g.1 (List.length_eq_zero_iff.1 (by omega))]
      by_cases g : kind.val = 2 ∧ m.length + 1 + 1 + 1 + 1 + 1 + 1 = 8
      · rw [if_pos g]; obtain ⟨y, z, rfl⟩ := List.length_eq_two.1 (show m.length = 2 by omega)
        cases o; exacts [rfl, (h2 _ _ _ g.1 rfl rfl).elim]
      rw [if_neg g]
      by_cases g : kind.val = 4 ∧ m.length + 1 + 1 + 1 + 1 + 1 + 1 = 9 ∧ (m.getD 1 []).length = 2
      · rw [if_pos g]; obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 (show m.length = 3 by omega)
        obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (show y.length = 2 from g.2.2)
        cases o; exacts [rfl, (h4 _ _ _ _ _ g.1 rfl rfl).elim]
      rw [if_neg g]
      by_cases g : kind.val = 3 ∧ m.length + 1 + 1 + 1 + 1 + 1 + 1 = 8
      · rw [if_pos g]; obtain ⟨y, z, rfl⟩ := List.length_eq_two.1 (show m.length = 2 by omega)
        cases o; exacts [rfl, (h3 _ _ _ g.1 rfl rfl).elim]
      · rw [if_neg g]
  · simp only [Option.filter]; split_ifs with g
    · simp only [Option.elim]; rw [if_pos ⟨by simp, rfl, rfl⟩]; rfl
    · simp only [List.length_cons, decide_eq_true_eq] at g
      cases homes s.committees roster; · rfl
      simp only [named', List.length_cons, Option.elim]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
variable (k)
theorem wrapping_does : Does k (2 ^ 11) (fun β => _root_.Cost.both (held k β) (cnt (α := Party G))) (fun x => wrapping k x.2 (keyAt x.1 x.2))
    (fun _ _ => _root_.Cost.both cnt wrapped) ⟨19 * 2 ^ 11, 11, 0, 5, 0, 0, 1, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ S x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply wLe
    · beta_reduce; apply wOnce (r' := sized 12546) (wrapping k x.2)
      · unfold keyAt; exact Ev.within Ev.wantCode (by decide)
      intro y _; unfold wrapping; apply wNeed (evKey Ev.want); intro _
      apply wNext (wEnc (Ev.within (Ev.encoded inferInstance) (by decide +kernel))); intro o
      apply wElim inferInstance
      exacts [fun _ => wFail, fun z _ => wPure Ev.want]
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
abbrev launchCost : Poly := ⟨13 * 2 ^ 43, 63 * 2 ^ 8, 0, 39 * 2 ^ 9, 0, 0, 1859, 0⟩
theorem launch_made : Made (5 * 2 ^ 19) fun g => ∀ E β π [Lends E G k β π] δ φ j (x : Wires G × Link G × Message G) w,
    _root_.Cost.both (held k β) (_root_.Cost.both (wl β) body) x w → x.2.1.n = 0 → j < 2 ^ 290 → Grown j x.1 →
    Wt E δ β φ w (pin (wires k β j) x.1) (launch k x.1 x.2.1 x.2.2) out (wires k β (j + 1)) g (launchCost.at β π φ + φ.show) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j x w h n hj gr => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have F := wl.fine h.2.1
    apply wLe
    · unfold launch; apply wNext wSource; intro u
      apply wNext
      · apply wAll ((evFlat inferInstance fun z => inferInstance).fewer (targets_few L.ok.1 F _))
        exact fun z _ => (wrapping_does k).call (x := (x.1, z.a)) Ev.want
      intro sent; apply wNext (r := any)
      · exact wIte Ev.wantCode (fun _ => wSource) fun _ => wPure Ev.want
      intro u'; apply wNext wNonce
      rintro ⟨y, uy, gy, ey⟩
      have : Has _ y uy := ⟨gy⟩
      apply wNext
      · have : Ev E (pair (pair (pair (pair w u.w) sent.w) u'.w) uy) (if x.2.1.party ∈ x.2.1.task.rounders then x.2.1.task.candidates else 0) (upto 64) _ _ :=
          Ev.wantCode.upto (by have := cands_le F.ok; split_ifs <;> omega)
        apply wAll; · infer_instance
        exact fun z _ => wSeed
      intro seeds; apply wOnce (r' := wl β) (pushed x.1 x.2.2)
      · have : Ev E (pair (pair (pair (pair (pair w u.w) sent.w) u'.w) uy) seeds.w) (fun i => (sent.a.lookup i).getD ([], 0)) sentTo _ _ :=
          (evOver (g := fun _ => ([], 0)) inferInstance evZero fun y u g => (ev_id g).tag 1 fun _ g => ⟨some y, ⟨rfl, g⟩, rfl⟩).as fun _ u => u.1
        exact mkLink h.2.1.2
      intro l el; unfold pushed; apply wBind (ready k β (j + 1) x.1.links.length l.a)
      · apply wModify; intro z
        exact evEq (y := { x.1 with links := x.1.links ++ [l.a] }) (by rw [z.ok.2]) (evPush gr hj (by rw [el]; exact n.le.trans (Nat.zero_le _))
          (by rw [el]; exact ⟨(by rintro (rfl : y = []); cases ey), fun q => (q (h.2.1.2.2.1 n).1).elim⟩) Ev.want)
      intro u''
      apply wFrom (y := (l.a, x.1.links.length, Response.sent x.2.2)) (r' := _root_.Cost.both (wl β) (_root_.Cost.both (sized β) said))
        (evBoth Ev.want (evBoth (Ev.within Ev.wantCode (bitsLow E (by decide +kernel))) Ev.want))
      exact fun u g => (put_made k).spec E β π δ φ (j + 1) _ u g (by rw [el]; exact n.le.trans (Nat.zero_le _))
        (by rw [el]; exact fun q => (q (h.2.1.2.2.1 n).1).elim) l.a rfl
    · exact paidShow E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem few_ev [L : Lends E G k β π] {d : Bytes} (h : Ev E v d (sized β) c m) :
    Ev E v (few d) (maybe (strings β 9)) (.comp decodeFew_made.code c) (m + (2 ^ 13 * β + 2 ^ 24) + 1) :=
  h.comp fun u => decodeFew_made.spec E β d u L.large.2.2
abbrev openCost : Poly := ⟨55 * 2 ^ 41, 23 * 2 ^ 12, 0, 41 * 2 ^ 9, 1, 0, 1863, 0⟩
theorem opening_made : Made (2 ^ 22) fun g => ∀ E β π [Lends E G k β π] δ φ j (x : Party G × Bytes) w, _root_.Cost.both (sized β) (sized β) x w → j < 2 ^ 290 →
    Wt E δ β φ w (wires k β j) (startRun k x.1 x.2) out (wires k β (j + 1)) g (openCost.at β π φ + φ.show) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j x w h hj => ?_, ?_⟩
  · have : Has (_root_.Cost.both seat (sized β)) x w := ⟨⟨h.1.1, h.1.1 ▸ seat_size _⟩, h.2⟩
    apply wLe
    · rw [opening_eq]; apply wGet; intro s
      apply wElim (few_ev k Ev.want)
      · exact fun _ => wFail
      intro p _; apply wIte Ev.wantCode
      swap; · exact fun _ => wFail
      intro _; apply wElim inferInstance
      · exact fun _ => wFail
      intro ρ _; apply wOnce (x := chosen ρ.a (p.a.getD 4 [])) (fun S => named' s.a x.1 p.a ρ.a S >>= begun k s.a x.1 p.a)
        ((chosen_makes k).call (x := (ρ.a, p.a.getD 4 [])) (evBoth Ev.want (Ev.within Ev.wantCode (by have := L.large.1; omega))))
      intro S eS
      apply wNext ((named_does k).call (x := (s.a, x.1, p.a, ρ.a, S.a)) (evSuch (eS ▸ (card_filter_le ..).trans (card_on _)) Ev.want))
      intro t; unfold begun; apply wNeed Ev.wantCode; intro _
      apply wNext wCount; intro n
      apply wNext (wStart (Ev.within Ev.wantCode (bitsLow E (by decide +kernel))) Ev.want)
      rintro ⟨y, uy, gy, ey⟩
      have : Has _ y uy := ⟨gy⟩
      apply wElim (evSent Ev.want)
      · exact fun _ => wFail
      intro b eb
      have ok := ey b.a (by cases y <;> cases eb; rfl)
      apply wFrom (y := (s.a, ({ party := x.1, task := t.a.1, parts := p.a, runBelow := .inl n.a, first := n.a, keys := t.a.2 } : Link G), b.a))
        (r' := _root_.Cost.both (held k β) (_root_.Cost.both (wl β) body))
      · have : Ev E (pair (pair (pair (pair (pair (pair (pair (pair w s.w) p.w) ρ.w) S.w) t.w) n.w) uy) b.w) t.a.1 task _ _ := Ev.passed (β := β) Ev.want ok.1
        have := evInl (E := E) (v := pair (pair (pair (pair (pair (pair (pair (pair w s.w) p.w) ρ.w) S.w) t.w) n.w) uy) b.w) (x := n.a) Ev.want
        exact evBoth Ev.want (evBoth (mkLink ⟨.inl ok.2, fun _ => ⟨rfl, rfl⟩, nofun⟩) Ev.want)
      · exact fun u g => (launch_made k).spec E β π δ φ j _ u g rfl hj s.ok.2
    · exact paidShow E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs.Wire
