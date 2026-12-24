import Small.TopHeap
/-! The run of keccak_f on a heap with one block. -/
namespace Small
open Threshold Threshold.Processor
open Lang Kp

/-- The leakage of keccak_f: that of its run on zeros. -/
def keccakLeaks : Events := trace keccakOracle keccak_f [List.replicate 25 0]
theorem keccak_wf : (keccak_f.body.wf keccak_f.head false [] []).isOk = true := by decide +kernel
theorem keccak_checked : keccak_f.checked = true := by decide +kernel
theorem keccak_plain : keccak_f.body.plain = true := by decide +kernel
theorem keccak_full (O : Oracle) (A : Bytes) (h : A.length = 25) :
    ∃ t, (full O keccak_f.body (keccak_f.head.frame [] ([A].map (·.toArray))) []).1 = some t ∧ t.arr 0 = Keccak.f A.toArray ∧
      noLeak (full O keccak_f.body (keccak_f.head.frame [] ([A].map (·.toArray))) []).2 = [] := by
  have d := keccak_f_does (O := O) (a := A.toArray) (by simpa using h) []
  have e : St.of (keccak_f.head.frameV []) (keccak_f.head.frameA [A.toArray]) = keccak_f.head.frame [] ([A].map (·.toArray)) := rfl
  unfold wp at d
  rw [e, show ([] : Events) = noLeak [] from rfl, den_eq_full] at d
  rcases hx : full O keccak_f.body (keccak_f.head.frame [] ([A].map (·.toArray))) [] with ⟨_ | t, u⟩ <;> rw [hx] at d
  · exact d.elim
  · obtain ⟨d1, r, -, d2⟩ := d
    refine ⟨t, congrArg Prod.fst hx, ?_, (congrArg (fun r => noLeak r.2) hx).trans d1⟩
    rw [← d2]
    rcases t with ⟨v, ⟨_ | ⟨x, l⟩⟩⟩ <;> rfl
theorem keccak_trace (O : Oracle) (A : Bytes) (h : A.length = 25) :
    trace O keccak_f [A] = (full O keccak_f.body (keccak_f.head.frame [] ([A].map (·.toArray))) []).2 :=
  trace_of_fits _ _ _ (by rw [List.map_singleton, h]; rfl)
theorem keccak_leaks (O : Oracle) (A : Bytes) (h : A.length = 25) :
    (full O keccak_f.body (keccak_f.head.frame [] ([A].map (·.toArray))) []).2 = keccakLeaks := by
  obtain ⟨_, -, -, n1⟩ := keccak_full O A h
  obtain ⟨_, -, -, n2⟩ := keccak_full O (List.replicate 25 0) rfl
  rw [← keccak_trace O _ h] at n1 ⊢
  rw [← keccak_trace O _ rfl] at n2
  rw [same_leaks keccak_checked (fun a ha => by obtain rfl : a = 0 := by simpa using ha
                                                decide +kernel) (by simp [h]) n1 n2, trace_plain O keccakOracle keccak_plain]
  rfl

theorem keccak_big (O : Oracle) (A : Bytes) (h : A.length = 25) :
    ∃ m', Big O (fun _ => true) keccak_f.body (inner keccak_f.head (wholes [A]) (heapOf [A])) (entered keccak_f.head [] (heapOf [A])) 0
        keccakLeaks (some (m', 0)) ∧ noLeak keccakLeaks = [] ∧ (left (heapOf [A]) m').arr 0 = Keccak.f A.toArray := by
  obtain ⟨sc, hw⟩ : ∃ sc, keccak_f.body.wf keccak_f.head false [] [] = .ok sc := by
    have := keccak_wf
    cases e : keccak_f.body.wf keccak_f.head false [] [] with
    | ok sc => exact ⟨sc, rfl⟩
    | error _ => rw [e] at this; cases this
  obtain ⟨t, f1, f2, f3⟩ := keccak_full O A h
  have f4 := keccak_leaks O A h
  have ap := entry_apart keccak_f.head [A]
  generalize keccak_f.head = g at *
  generalize keccak_f.body = b at *
  have e1 : inner g (wholes [A]) (heapOf [A]) = wholes [A] ++ fresh [A].length g.locals := by simp [inner, heapOf]
  have e2 : entered g [] (heapOf [A]) = g.frame [] ([A].map (·.toArray)) := by simp [entered, Head.frame, heapOf]
  change Apart _ (inner _ (wholes _) (heapOf _)) (entered _ [] (heapOf _)) at ap
  rw [e1, e2] at ap ⊢
  have tw := Stmt.twin (O := O) _ hw ap []
  rw [start_view] at tw
  unfold full at f1 f3 f4
  rcases e : (hexec (askO O) keepAll b _ _).run.run [] with ⟨r, u⟩
  rw [e, f1] at tw
  obtain ⟨tw1, tw2⟩ := tw
  rw [← tw1] at f3 f4
  rcases r with _ | m'
  · exact tw2.elim
  obtain ⟨rfl, kp⟩ := tw2
  have q := commits_quiet f3
  have big := big_of_hexec (dur := fun _ => true) _ _ _ 0 _ _ e (no_fault f3)
  rw [upTo_passes (passes_quiet q 0), passes_quiet q 0, if_pos rfl, q] at big
  have f4 : u = keccakLeaks := f4
  refine ⟨m', f4 ▸ big, f4 ▸ f3, ?_⟩
  have at_ : Places.at (wholes [A] ++ fresh [A].length g.locals) 0 = ⟨0, 0, A.length⟩ := by simp [Places.at, wholes]
  have sz : (m'.arr 0).size = A.length := by rw [kp.size]; simp [frame_arr]
  have n : 0 < m'.arrs.size := by rw [kp.n]; simp [Head.frame]
  rw [view_arr, at_, St.read, slice_all sz] at f2
  rw [← f2]
  simp [left, heapOf, St.arr, Array.getD_eq_getD_getElem?, Array.getElem?_extract, n, Nat.succ_le_of_lt n]
end Small
