import Sponge.LangProof
import Sponge.LangForm
import Small.TopHeap
/-! The sponge over a table: result and leakage. -/
namespace Threshold.Lang
variable {π : Sponge.St → Sponge.St} {O : Oracle}
theorem hasherOn_plain (e : Nat → Expr) (d : Dom) (k : Nat) : ((hasher d k).with (tableOf e)).body.plain = true := by
  rw [hasher_on]; exact on_plain (tableOf_plain e) _ (hasher_plain d k)
/-- The leakage of the sponge depends on the lengths only. -/
theorem hasherOn_leaks (d : Dom) (bs : List Vec) (y : Vec) (hy : y.size < 2 ^ 64) :
    (full O ((hasher d bs.length).on π).body ((hasher d bs.length).head.frame [] (bs ++ [y])) []).2 ++ [.leak []] =
      hashLeaksOn d (bs.map (·.size)) y.size := by
  obtain ⟨t1, a1, n1⟩ := hasherOn_quiet (O := O) (table_computes (π := π)) d bs y hy
  obtain ⟨t2, a2, n2⟩ := hasherOn_quiet (O := O) flat_computes d (bs.map fun b => zeros b.size) (zeros y.size) (by rw [size_zeros]; exact hy)
  rw [List.length_map] at a2 n2
  have lo : ∀ as as' : List Vec, as.map (·.size) = as'.map (·.size) → as.length = bs.length + 1 →
      Low ((hasher d bs.length).head.env true) ((hasher d bs.length).head.frame [] as) ((hasher d bs.length).head.frame [] as') :=
    fun as as' e l => Low.frame _ (SameLow.nil _ _) ⟨by simpa using congrArg List.length e, fun i hi => by
      have l' : as'.length = as.length := by simpa using (congrArg List.length e).symm
      have : as.length ≤ i := Nat.le_of_not_lt fun k => by rw [Nat.zero_add, hasher_arr d _ i (by omega)] at hi; cases hi
      rw [List.getElem?_eq_none this, List.getElem?_eq_none (l' ▸ this)]⟩ e
  have go : ∀ (ρ : Nat → Expr), Mute ρ → ∀ (as : List Vec) u, as.map (·.size) = (bs ++ [y]).map (·.size) →
      (full O ((hasher d bs.length).with (tableOf ρ)).body ((hasher d bs.length).head.frame [] as) []).1 = some u →
      noLeak (full O ((hasher d bs.length).with (tableOf ρ)).body ((hasher d bs.length).head.frame [] as) []).2 = [] →
      (full O ((hasher d bs.length).with (tableOf ρ)).body ((hasher d bs.length).head.frame [] as) []).2 =
        ((exec' (withBody flat (hasher d bs.length).body) ((hasher d bs.length).head.frame [] (bs ++ [y])) fun _ => .done).feedO O []).1.map unseen :=
    fun ρ hρ as u e a n => by
      obtain ⟨ev, k1, k2⟩ := Sims.on (O := O) seen_keeps hρ mute_flat _ _ _ (hasher_okOn d bs.length)
        (lo as (bs ++ [y]) e (by simpa using congrArg List.length e)) []
      rw [hasher_on] at a n ⊢
      unfold full at a n ⊢
      have a' : ((exec (askO O) keepAll (withBody (tableOf ρ) (hasher d bs.length).body) ((hasher d bs.length).head.frame [] as)).run []).1 = some u := a
      rw [a'] at k2
      obtain ⟨_, -, k2⟩ := k2
      have k1' : ((exec (askO O) keepAll (withBody (tableOf ρ) (hasher d bs.length).body) ((hasher d bs.length).head.frame [] as)).run.run []).2 = ev :=
        k1.trans (List.nil_append _)
      rw [k1'] at n ⊢
      have := k2 (fun _ => .done) []
      rw [n, feedO_done] at this
      exact (unseen_seen n).symm.trans (congrArg (List.map unseen) (this.trans (List.append_nil _)).symm)
  have e2 := go _ mute_flat _ _ (by simp [Function.comp_def]) a2 n2
  have e1 : (full O ((hasher d bs.length).with (table π)).body _ []).2 = (full O ((hasher d bs.length).with flat).body _ []).2 :=
    (go _ mute_pick _ _ rfl a1 n1).trans e2.symm
  rw [← only_leaks n1, e1, hashLeaksOn, List.length_map, ← trace_plain O keccakOracle (p := (hasher d bs.length).with flat)
    (hasherOn_plain ..), trace_of_fits _ ((hasher d bs.length).with flat) _ (hasher_fits _ _ _ (by simp))]
  have : List.map (·.toArray) ((bs.map (·.size) ++ [y.size]).map (List.replicate · 0)) = (bs.map fun b => zeros b.size) ++ [zeros y.size] := by
    simp [zeros, Function.comp_def]
  rw [this]; rfl
end Threshold.Lang
namespace Small
open Threshold Threshold.Processor
open Lang
open Sponge (sponge firstBlock keccakF)
theorem hasherOn_big {π : Sponge.St → Sponge.St} (O : Oracle) (d : Dom) (hπ : d = .cshake → π firstBlock = keccakF firstBlock)
    (parts : List Bytes) (y : Bytes) (hy : y.length < 2 ^ 64) {sc : List Nat}
    (hw : (hasher d parts.length).body.wf (hasher d parts.length).head false [] [] = .ok sc) :
    ∃ t m', Big O (fun _ => true) ((hasher d parts.length).on π).body
        (inner (hasher d parts.length).head (wholes (parts ++ [y])) (heapOf (parts ++ [y])))
        (entered (hasher d parts.length).head [] (heapOf (parts ++ [y]))) 0 t (some (m', 0)) ∧ noLeak t = [] ∧
      t ++ [.leak []] = hashLeaksOn d (parts.map (·.length)) y.length ∧
      (left (heapOf (parts ++ [y])) m').arr parts.length = (stream (sponge π) d parts.flatten y.length).toArray := by
  have ap := entry_apart (hasher d parts.length).head (parts ++ [y])
  have e1 : inner (hasher d parts.length).head (wholes (parts ++ [y])) (heapOf (parts ++ [y])) =
      wholes (parts ++ [y]) ++ fresh (parts ++ [y]).length (hasher d parts.length).head.locals := by simp [inner, heapOf]
  have e2 : entered (hasher d parts.length).head [] (heapOf (parts ++ [y])) =
      (hasher d parts.length).head.frame [] ((parts ++ [y]).map (·.toArray)) := by simp [entered, Head.frame, heapOf]
  change Apart _ (inner _ (wholes _) (heapOf _)) (entered _ [] (heapOf _)) at ap
  rw [e1, e2] at ap ⊢
  have wf : ((hasher d parts.length).on π).body.wf (hasher d parts.length).head false [] [] = .ok sc := by
    rw [Proc.on, hasher_on]; exact on_wf (π := π) _ (hasher_named ..) hw
  have tw := Stmt.twin (O := O) _ wf ap []
  rw [start_view] at tw
  obtain ⟨t, f1, f2, f3⟩ := hasherOn_full (O := O) hπ (parts.map (·.toArray)) y.toArray (by simpa using hy)
  have f4 := hasherOn_leaks (π := π) (O := O) d (parts.map (·.toArray)) y.toArray (by simpa using hy)
  have e3 : parts.map (·.toArray) ++ [y.toArray] = (parts ++ [y]).map (·.toArray) := by simp
  rw [List.length_map] at f2
  rw [List.length_map, e3] at f1 f3 f4
  unfold full at f1 f3 f4
  generalize ((hasher d parts.length).on π).body = B at tw f1 f3 f4 ⊢
  rcases e : (hexec (askO O) keepAll B _ _).run.run [] with ⟨r, u⟩
  rw [e, f1] at tw
  obtain ⟨tw1, tw2⟩ := tw
  rw [← tw1] at f3 f4
  rcases r with _ | m'
  · exact tw2.elim
  obtain ⟨rfl, kp⟩ := tw2
  have q := commits_quiet f3
  have big := big_of_hexec (dur := fun _ => true) _ _ _ 0 _ _ e (no_fault f3)
  rw [upTo_passes (passes_quiet q 0), passes_quiet q 0, if_pos rfl, q] at big
  refine ⟨u, m', big, f3, by simpa [Function.comp_def] using f4, ?_⟩
  have at_ : Places.at (wholes (parts ++ [y]) ++ fresh (parts ++ [y]).length (hasher d parts.length).head.locals) parts.length =
      ⟨parts.length, 0, y.length⟩ := by simp [Places.at, wholes, List.getElem?_append_left]
  have sz : (m'.arr parts.length).size = y.length := by rw [kp.size]; simp [frame_arr, List.getElem?_append_left]
  have n : parts.length < m'.arrs.size := by rw [kp.n]; simp [Head.frame]
  rw [view_arr, at_, St.read, slice_all sz] at f2
  have : (parts.map (·.toArray)).flatMap (·.toList) = parts.flatten := by simp [List.flatMap_map, List.flatMap_id']
  rw [this, List.size_toArray] at f2
  rw [← f2]
  simp [left, heapOf, St.arr, Array.getD_eq_getD_getElem?, Array.getElem?_extract, n, Nat.succ_le_of_lt n]
end Small
