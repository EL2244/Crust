import MoulinHelped.Counted.Proof.Programs.WireAct
import MoulinHelped.Counted.Proof.Programs.WireOpen
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs.Wire
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' n β π : ℕ} {l : Link G} {s : Wires G}

instance {y : Bytes} [h : Ev E v (y.drop 1) (sized a) c m] : Ev E v y.tail (sized a) c m := List.drop_one ▸ h
def appended (s : Wires G) (b : Message G) (l : Link G) : W G Bytes := set { s with links := s.links ++ [l] } >>= fun _ => l.put s.links.length (.sent b)
def opened (s : Wires G) (e : ℕ) (ts : List ℕ) (y : Bytes) (l : Link G) : W G Bytes :=
  (if l.fast = true then down (.fastSign l e ts y) else down (.sign e ts y)) >>= fun x => (sentOf x).elim failure fun b => appended s b l
def waves (s : Wires G) (l : Link G) (p : List Bytes) (e : ℕ) : W G Bytes :=
  need' (p.getD 0 [] = l.sid ∧ p.getD 1 [] = le 1 (p.getD 1 []).tail.length ++ (p.getD 1 []).tail ∧
    (((p.getD 3 []).getD 0 0).val = 1 ∨ ((p.getD 3 []).getD 0 0).val = 2) ∧ l.attempts = 0 ∧ 1 ≤ (p.getD 1 []).tail.length ∧
    (p.getD 1 []).tail.length ≤ 32) >>= fun _ =>
  down .look >>= fun y => Hash "sign" [l.digest, p.getD 1 [], p.getD 2 [], p.getD 3 []] >>= fun dg =>
  opened s e ((p.getD 1 []).tail.map (·.val)) (p.getD 2 []) { l with
    runBelow := .inr y.1.length, digest := dg, start := l.n, attempts := (p.getD 1 []).tail.length, live := 0
    picks := if (p.getD 3 []).getD 0 0 = 1 then (p.getD 1 []).tail else []
    fast := decide ((p.getD 3 []).getD 0 0 = 1) }
theorem wave_eq (i : ℕ) (d : Bytes) : act k (.sign i d) = MonadState.get >>= fun s => s.links[i]?.elim failure fun l => (few d).elim failure fun p =>
    if p.length = 4 ∧ (p.getD 3 []).length = 1 then l.runBelow.getRight?.elim failure (waves s l p) else failure := by
  simp only [act]; congr 1; funext s
  cases s.links[i]? with
  | none => rfl
  | some l =>
    unfold few
    rcases decodeParts d with _ | _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_ | ⟨z, _ | ⟨z', e⟩⟩, _ | ⟨e', p⟩⟩⟩⟩⟩ <;> try rfl
    case some.cons.cons.cons.cons.cons.nil.nil =>
      rcases l with ⟨_, _, _, e | e⟩; · rfl
      have one : z.val = 1 ↔ z = 1 := (Fin.ext_iff (b := 1)).symm
      have two : z.val = 2 ↔ z = 2 := (Fin.ext_iff (b := 2)).symm
      simp only [Option.filter, List.length_cons, List.length_nil, Option.elim, waves, opened, Sum.getRight?_inr, List.getD_cons_zero,
        List.getD_cons_succ, ← counted_val, one, two, mem_Icc, decide_eq_true_eq]
      simp only [show 0 + 1 + 1 + 1 + 1 ≤ 9 from by decide, if_true, map_eq_pure_bind, Common.bind_assoc, pure_bind, and_self]
      simp only [List.getD_cons_zero, List.getD_cons_succ, one, two, decide_eq_true_eq]
      congr 1; funext _; congr 1; funext _; congr 1; funext _
      split_ifs <;> exact bind_same fun x => by cases x <;> rfl
    all_goals simp only [Option.filter]; split_ifs <;> first | rfl | simp_all
variable (k)
abbrev waveCost : Poly := ⟨13 * 2 ^ 43, 37 * 2 ^ 9, 0, 15 * 2 ^ 10, 1, 0, 1282, 0⟩
theorem wave_moves : MovesShow k (2 ^ 22) (fun β => _root_.Cost.both (sized (α := ℕ) β) (sized (α := Bytes) β)) (fun x => .sign x.1 x.2) waveCost := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j x w h hj => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have := L.large.1
    apply wLe
    · beta_reduce; rw [wave_eq]; apply wGet; intro s
      apply wElim inferInstance
      · exact fun _ => wFail
      intro l e; apply wElim (few_ev k Ev.want)
      · exact fun _ => wFail
      intro p _; apply wIte Ev.wantCode
      swap; · exact fun _ => wFail
      intro _; apply wElim (r' := cnt) (Ev.into' inferInstance)
      · exact fun _ => wFail
      intro i ei; unfold waves
      apply wNeed Ev.wantCode; intro ok; apply wNext wLook; intro y
      apply wNext (wHashes (bitsWide E (by decide +kernel))); intro dg
      have old := s.ok.2.2.1 _ (List.mem_of_getElem? e)
      apply wOnce (opened s.a i.a ((p.a.getD 1 []).tail.map (·.val)) (p.a.getD 2 [])) (r' := wl β)
      · have := evInr (E := E) (v := pair (pair (pair (pair (pair (pair w s.w) l.w) p.w) i.w) y.w) dg.w) (x := y.a.1.length) Ev.want
        have : Ev E (pair (pair (pair (pair (pair (pair w s.w) l.w) p.w) i.w) y.w) dg.w) (p.a.getD 1 []).tail.length (upto 32) _ _ :=
          Ev.wantCode.upto ok.2.2.2.2.2
        have : Ev E (pair (pair (pair (pair (pair (pair w s.w) l.w) p.w) i.w) y.w) dg.w) (decide ((p.a.getD 3 []).getD 0 0 = 1)) (sized 2) _ _ :=
          (Ev.wantCode (e := ((p.a.getD 3 []).getD 0 0).val = 1)).bool (by rw [decide_eq_true_eq, Fin.ext_iff]; rfl)
        have : Ev E (pair (pair (pair (pair (pair (pair w s.w) l.w) p.w) i.w) y.w) dg.w)
            (if (p.a.getD 3 []).getD 0 0 = 1 then (p.a.getD 1 []).tail else []) picking _ _ := (Ev.wantCode (e := ((p.a.getD 3 []).getD 0 0).val = 1)).branch
          (fun _ => test_zero) (fun g => (evShort (y := (p.a.getD 1 []).tail) (b := 2 ^ 16 + 2) Ev.wantCode (by have := ok.2.2.2.2.2; omega)).as fun _ u => by
            rwa [if_pos (Fin.ext g)]) fun g => (⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩ : Ev E _ ([] : Bytes) picking (.num 1) 2).as fun _ u => by
              rwa [if_neg fun q => g (congrArg Fin.val q)]
        exact have r : l.a.runBelow.isRight := by revert ei; cases l.a.runBelow <;> simp
          mkLink ⟨l.ok.2.1.imp_right fun g => ⟨rfl, g.2⟩, fun n => by have := (l.ok.2.2.1 n).2; revert r this; cases l.a.runBelow <;> simp,
            fun _ => l.ok.2.2.2 r⟩
      intro l' el; unfold opened
      have T : Ev E (pair (pair (pair (pair (pair (pair (pair w s.w) l.w) p.w) i.w) y.w) dg.w) l'.w) ((p.a.getD 1 []).tail.map (·.val))
          (fits (16 * β) (many (sized 9) β)) _ _ :=
        ((evShort (b := 258) Ev.wantCode (by have := ok.2.2.2.2.2; omega)).comp fun u g => cells_made.spec E 258 _ u (by decide) g).as
          fun _ g => ⟨g.1.le (g.1.1.trans (by omega)), g.2.trans (by omega)⟩
      apply wNext (r := said)
      · apply wIte Ev.wantCode
        · exact fun _ => wMono (wOpen (evTrim Ev.want) Ev.want T (Ev.within Ev.wantCode (by omega))) (fun _ _ g => g.1) fun _ _ => id
        · exact fun _ => wMono (wWave Ev.want T (Ev.within Ev.wantCode (by omega))) (fun _ _ g => g.1) fun _ _ => id
      intro z
      apply wElim (evSent Ev.want)
      · exact fun _ => wFail
      intro b eb
      unfold appended; apply wBind (ready k β (j + 1) s.a.links.length l'.a)
      · exact wSet (evPush s.ok.2 hj (by rw [el]; exact old.1.trans (by omega)) (by rw [el]; exact ⟨old.2.1, fun _ => rfl⟩) Ev.want)
      intro u
      apply wFrom (y := (l'.a, s.a.links.length, Response.sent b.a)) (r' := _root_.Cost.both (wl β) (_root_.Cost.both (sized β) said))
        (evBoth Ev.want (evBoth (Ev.within Ev.wantCode (by omega)) Ev.want))
      exact fun u g => (put_made k).spec E β π δ φ (j + 1) _ u g (by rw [el]; exact old.1.trans (by omega)) (by rw [el]; exact fun _ => rfl) l'.a rfl
    · exact paidShow E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem start_moves : MovesShow k (2 ^ 22) (fun β => _root_.Cost.both (sized (α := Party G) β) (sized (α := Bytes) β)) (fun x => .start x.1 x.2) openCost :=
  ⟨_, fun E β π _ δ φ j x w h hj => (opening_made k).spec E β π δ φ j x w h hj, Sized.out⟩

end MoulinHelped.Counted.Programs.Wire
