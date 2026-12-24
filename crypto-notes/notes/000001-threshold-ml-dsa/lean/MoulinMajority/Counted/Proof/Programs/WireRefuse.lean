import MoulinMajority.Counted.Proof.Programs.WireAct
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Wire
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' : Code} {a b i m m' β π : ℕ} {l : Link G}

abbrev Where := ℕ × (StreamId ⊕ List Bytes × Bool)
abbrev whereRep : _root_.Cost.Rep Where := _root_.Cost.both cnt (sized (2 ^ 12))
def runUses : List Use := .point false :: .point true :: .deal false :: .deal true :: .rounding :: (List.finRange 32).map .opening
theorem runUses_made : Made 500 fun g => ∀ E v, Ev E v runUses (many (sized 11) 37) g 500 := by
  have s : (code runUses).size ≤ 500 := by decide +kernel
  exact ⟨quote (code runUses), fun E v => ⟨_, _, run_quote E v _, many_code fun x _ => ⟨rfl, Small.out x⟩, s⟩, (size_quote _).trans_le s⟩
instance : Ev E v runUses (many (sized 11) 37) runUses_made.code 500 := runUses_made.spec E v
def streamsOn (x : ℕ × ℕ × Prop) (y : List Bytes) (i j : Fin (2 ^ 16)) (h : Bool) : List Where :=
  (x.1, .inr (y, h)) :: if x.2.2 then runUses.map fun u => (x.2.1, .inl (u, h, i, j)) else []
theorem streamsOn_made : Made 2000 fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both cnt (_root_.Cost.both cnt (sized (α := Prop) 2))) (_root_.Cost.both (sized (α := List Bytes) 600)
    (_root_.Cost.both (sized (α := Fin (2 ^ 16)) 17) (_root_.Cost.both (sized (α := Fin (2 ^ 16)) 17) (sized (α := Bool) 2)))))),
    Ev E z.w (streamsOn z.a.1 z.a.2.1 z.a.2.2.1 z.a.2.2.2.1 z.a.2.2.2.2) (many whereRep 38) g (2 ^ 13) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have A : Ev E z.w (Sum.inr (z.a.2.1, z.a.2.2.2.2) : StreamId ⊕ List Bytes × Bool) (sized (2 ^ 12)) _ _ :=
      (codeInr (h := Ev.wantCode)).within (by decide +kernel)
    have B := fun u : Held (sized (α := Use) 11) => (codeInl (β := List Bytes × Bool) (h := Ev.wantCode (E := E) (v := pair z.w u.w)
      (e := ((u.a, z.a.2.2.2.2, z.a.2.2.1, z.a.2.2.2.1) : StreamId)))).within (b := 2 ^ 12) (by decide +kernel)
    have C : Ev E z.w (runUses.map fun u => ((z.a.1.2.1, .inl (u, z.a.2.2.2.2, z.a.2.2.1, z.a.2.2.2.1)) : Where)) (many whereRep 37) _ _ := Ev.want
    unfold streamsOn; exact Ev.want.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def streamsBy (l : Link G) (x : ℕ × ℕ × Prop) (i j : Party G) : List Where :=
  [false, true].flatMap fun h => streamsOn x [l.sid, l.task.part i, l.task.part j] (.ofNat _ (l.task.number i)) (.ofNat _ (l.task.number j)) h
theorem streams_eq (o : Party G) : l.streamIds o = [(l.party, o), (o, l.party)].flatMap fun y =>
    streamsBy l (l.keys o, l.runs o, o ∈ l.task.partners l.party) y.1 y.2 := by
  unfold Link.streamIds streamsBy streamsOn; congr!
variable (k)
theorem streamsBy_makes : Makes k (2 ^ 16) (fun β => _root_.Cost.both (wl (G := G) β) (_root_.Cost.both (_root_.Cost.both cnt (_root_.Cost.both cnt (sized (α := Prop) 2))) (_root_.Cost.both (seat (G := G)) seat)))
    (fun x => streamsBy x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ _ => many whereRep (2 * 38)) ⟨49 * 2 ^ 16, 0, 0, 10, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have Y : Ev E w [x.1.sid, x.1.task.part x.2.2.1, x.1.task.part x.2.2.2] (sized 600) _ _ := Ev.within Ev.wantCode (by decide)
    have I : Ev E w (Fin.ofNat (2 ^ 16) (x.1.task.number x.2.2.1)) (sized 17) _ _ := Ev.wantCode.tight (size_le_of_lt (Fin.isLt _))
    have J : Ev E w (Fin.ofNat (2 ^ 16) (x.1.task.number x.2.2.2)) (sized 17) _ _ := Ev.wantCode.tight (size_le_of_lt (Fin.isLt _))
    apply Ev.le
    · apply (evBoth Y (evBoth I J)).keep; intro u hu; have : Has _ _ u := ⟨hu⟩
      beta_reduce; unfold streamsBy; apply evFlat (r := sized 2) (i := 2) Ev.want; intro z
      exact call1 (f := fun y : _ × _ × _ × _ × _ => streamsOn y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) (streamsOn_made.spec E)
        (evBoth (Ev.want (r := _root_.Cost.both cnt (_root_.Cost.both cnt (sized 2)))) (evBoth (c := .comp .fst (.comp .snd .fst)) (m := 5) ⟨_, _, rfl, hu.1, le_rfl⟩
          (evBoth (c := .comp .fst (.comp .snd (.comp .snd .fst))) (m := 7) ⟨_, _, rfl, hu.2.1, le_rfl⟩
          (evBoth (c := .comp .snd (.comp .snd (.comp .snd .fst))) (m := 7) ⟨_, _, rfl, hu.2.2, le_rfl⟩ (ev_snd z.ok)))))
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable {k} in
theorem refused_eq (o : Party G) : act k (.refused i o) = MonadState.get >>= fun s : Wires G => s.links[i]?.elim failure fun l =>
    need' (1 ≤ l.n ∧ o ∈ (seats l.task).erase l.party) >>= fun _ =>
      List.flatten <$> (l.streamIds o).mapM fun x => down (.sec (.refused x.1 x.2)) := by
  simp only [act]; congr 1; funext s; cases s.links[i]? <;> rfl
abbrev refuseCost : Poly := ⟨15 * 2 ^ 34, 2, 0, 28, 0, 152, 0, 0⟩
theorem refused_moves : Moves k (2 ^ 18) (fun β => _root_.Cost.both (sized (α := ℕ) β) (sized (α := Party G) β)) (fun x => .refused x.1 x.2) refuseCost := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j x w h hj => ?_, ?_⟩
  · have : Has (_root_.Cost.both (sized β) seat) x w := ⟨h.1, h.2.1, h.2.1 ▸ seat_size _⟩
    apply wLe
    · beta_reduce; rw [refused_eq]; apply wGet; intro s
      apply wElim inferInstance
      · exact fun _ => wFail
      intro l e; apply wNeed
      · have := (Ev.want (E := E) (v := pair (pair w s.w) l.w) (e := (seats l.a.task, l.a.party)) (r := _root_.Cost.both (many seat 256) seat)).comp
          (e' := (seats l.a.task).erase l.a.party) (r' := many seat 256)
          fun u p => eraseList_made.spec G E ⟨_, u, p⟩ (nodup_seats (wl.fine l.ok).ok)
        exact Ev.wantCode
      intro _
      apply wMono (S₁ := pin (wires k β j) s.a) (r := out) (hr := fun _ _ => id) (hS := Sub.out)
      apply wWider (a := 2 * (2 * 38) * 2 ^ 26 + 2) (by decide)
      apply wMap
      · apply wAll (k := 2 * (2 * 38)) (r := whereRep)
        · rw [streams_eq]
          apply (Ev.want (e := (l.a.keys x.2, l.a.runs x.2, x.2 ∈ l.a.task.partners l.a.party)) (r := _root_.Cost.both cnt (_root_.Cost.both cnt (sized 2)))).keep
          intro u hu
          exact evFlat (r := _root_.Cost.both seat seat) (i := 2) Ev.want fun z => (streamsBy_makes k).call (x := (l.a, _, z.a))
            (evBoth Ev.want (evBoth (Ev.inRound (ev_snd hu)) Ev.want))
        · exact fun z _ => wRefused Ev.want Ev.want
      · exact fun z => Ev.want
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Wire
