import SpongeKem.ReadsBoxA
/-! Sums, tags and sealed messages in the ideal store and its copy. -/
namespace E2E.AO
open MM Fields Classical Skel E2E E2E.RO E2E.AK
variable {K : Kem1} (Z : Alt K) (cd : Codec) (s : ISt K)

theorem dups_map {X X' : Type} [BEq X] [LawfulBEq X] [BEq X'] [LawfulBEq X'] {c : X → X'} (hc : ∀ x y, c x = c y → x = y) :
    ∀ (n : Nat) (l : List X), l.length ≤ n → (l.map c).eraseDups = l.eraseDups.map c
  | _, [], _ => rfl
  | n + 1, a :: l, h => by
    rw [List.map_cons, List.eraseDups_cons, List.eraseDups_cons, List.map_cons, List.filter_map,
      ← dups_map hc n _ (Nat.le_trans (List.length_filter_le ..) (Nat.le_of_succ_le_succ h))]
    congr 4
    funext b
    by_cases e : b = a
    · simp [e]
    · have : c b ≠ c a := fun z => e (hc _ _ z)
      simp only [Function.comp, beq_false_of_ne e, beq_false_of_ne this]
def tX (x : Id × KN K) : Id × KN Z.kem := (x.1, tN Z x.2)
theorem zip_tX (ids : List Id) (l : List (KN K)) : ids.zip (l.map (tN Z)) = (ids.zip l).map (tX Z) := by
  rw [List.zip_map_right]; rfl
theorem isVal_tN (n : KN K) : (∃ v, tN Z n = .val v) ↔ ∃ v, n = .val v :=
  exists_congr fun v => tN_inj Z (y := .val v)
theorem known_tI (th i w x) : (tI Z s).Known th i w (tX Z x) ↔ s.Known th i w x :=
  or_congr (isVal_tN Z _) (by rw [← priv_tI Z s]; exact Iff.rfl)
theorem tagOf_tI (th i w x) : (tI Z s).tagOf th i w (tX Z x) = s.tagOf th i w x := by
  obtain ⟨j, n⟩ := x
  have e := priv_tI Z s n (.vtag j i th w)
  cases n <;> first | rfl | (simp only [ISt.tagOf, ← e]; rfl)
theorem all_known (th i w) (l : List (Id × KN K)) : (∀ x ∈ l.map (tX Z), (tI Z s).Known th i w x) ↔ ∀ x ∈ l, s.Known th i w x := by
  simp only [List.forall_mem_map, known_tI]
theorem sum_tI (th i w) (l : List (Id × KN K)) : (l.map (tX Z)).map ((tI Z s).tagOf th i w) = l.map (s.tagOf th i w) := by
  rw [List.map_map]; exact List.map_congr_left fun x _ => tagOf_tI ..
theorem pend_tI (n) : (tI Z s).pend.filter (·.sk = tN Z n) = (s.pend.filter (·.sk = n)).map (tPend Z) := by
  refine List.filter_map.trans (congrArg _ (List.filter_congr fun e _ => ?_))
  exact decide_eq_decide.2 (tN_inj Z)
theorem oldest_tI (n) : (tI Z s).oldest (tN Z n) = (s.oldest n).map (tPend Z) := by
  unfold ISt.oldest; rw [pend_tI, List.getLast?_map]
theorem some_tI {p : KN K → Bool} {p' : KN Z.kem → Bool} (h : ∀ n, p' (tN Z n) = p n) :
    ((tI Z s).names.filter p').eraseDups = (s.names.filter p).eraseDups.map (tN Z) := by
  rw [← dups_map (inj_N Z) _ _ (Nat.le_refl _)]
  exact congrArg _ (List.filter_map.trans (congrArg _ (List.filter_congr fun e _ => h e)))
theorem secret_tN (n) : ISt.secretTags (tN Z n) = (ISt.secretTags n).map (tG Z) := by
  cases n <;> try rfl
  rw [tN_vk, ISt.secretTags, ISt.secretTags, zip_tX, List.filterMap_map, List.map_filterMap]
  congr 1
  funext ⟨j, n⟩
  cases n <;> rfl
theorem due_tI : (tI Z s).due = s.due.map (tN Z) := some_tI Z s fun n => by
  rw [bytes_tI]
  cases n <;> try rfl
  rw [tN_vk]
  exact decide_eq_decide.2 (by rw [zip_tX, all_known])
theorem waiting_tI (th i w) : (tI Z s).waiting th i w = (s.waiting th i w).map (tN Z) := some_tI Z s fun n => by
  rw [bytes_tI]
  cases n <;> rfl
variable {α α' : Type} {R : α → α' → Prop}
theorem comps_sim (th i w) (l : List (Id × KN K)) : ∀ {f f'}, (∀ s r, SimK Z R (f s r) (f' (tI Z s) (r.map (tX Z)))) →
    ∀ s, SimK Z R (ISt.comps th i w l s f) (ISt.comps th i w (l.map (tX Z)) (tI Z s) f') := by
  induction l with
  | nil => exact fun h s => h s []
  | cons x l ih =>
    intro f f' h s
    obtain ⟨j, n⟩ := x
    cases n
    case val v => exact key_sim Z s v (.vtag j i th w) fun s a => ih (fun s r => h s ((0, .val (a.take 64)) :: r)) s
    all_goals exact ih (fun s r => h s (_ :: r)) s
section
variable {f : ISt K → KP K α} {f' : ISt Z.kem → KP Z.kem α'} (h : ∀ s, SimK Z R (f s) (f' (tI Z s)))
include h
theorem unlock_sim (n) : SimK Z R (s.unlock cd n f) ((tI Z s).unlock cd (tN Z n) f') := by
  cases n <;> try exact h s
  next th i w ids l =>
  have p := pend_tI Z s (.vk th i w ids l)
  have o := fun s => oldest_tI Z s (.vk th i w ids l)
  have v := tN_vk Z th i w ids l
  rw [v] at p o ⊢
  simp only [ISt.unlock]
  rw [p, zip_tX, sum_tI, List.flatMap_map, show (fun e => (tPend Z e).hs) = fun e => e.hs.map (tN Z) from rfl, ← List.map_flatMap]
  refine exposeAll_sim Z _ (fun t => .ite (by rw [← ro_tI Z t]; exact Iff.rfl) (fun _ => .fail) fun _ => ?_) s
  rw [o, ← v]
  cases t.oldest (.vk th i w ids l) with
  | none => exact h _
  | some e =>
    simp only [Option.map_some, tPend, vals_tI]
    exact h _
theorem unlockAll_sim (l : List (KN K)) : ∀ s, SimK Z R (ISt.unlockAll cd l s f) (ISt.unlockAll cd (l.map (tN Z)) (tI Z s) f') := by
  induction l with
  | nil => exact h
  | cons n l ih => exact fun s => unlock_sim Z cd s ih n
end
theorem send_sim (n c) {f f'} (h : ∀ s b, SimK Z R (f s b) (f' (tI Z s) b)) :
    SimK Z R (s.send cd n c f) ((tI Z s).send cd (tN Z n) (tK Z c) f') := by
  unfold ISt.send
  rw [priv_tI]
  cases look s.priv (n, c) with
  | some x => exact h s x
  | none =>
    refine .same fun x => ?_
    have e := reveal_sim Z (if .der n c ∈ s.names then [(.der n c, x.take 64)] else [])
      (f' := fun t => ISt.unlockAll cd t.due t fun t => f' t x) (fun t => due_tI Z t ▸ unlockAll_sim Z cd (fun t => h t x) t.due t)
      { s with priv := ((n, c), x) :: s.priv }
    by_cases m : KN.der n c ∈ s.names
    · rw [if_pos m] at e ⊢; rw [if_pos (c := KN.der _ _ ∈ _) ((names_tI Z s).2 m)]; exact e
    · rw [if_neg m] at e ⊢; rw [if_neg (c := KN.der (tN Z n) (tK Z c) ∈ _) fun z => m ((names_tI Z s).1 z)]; exact e
theorem sendAll_sim {f f'} (h : ∀ s, SimK Z R (f s) (f' (tI Z s))) (l : List (KN K × KCall K)) :
    ∀ s, SimK Z R (ISt.sendAll cd l s f) (ISt.sendAll cd (l.map (tG Z)) (tI Z s) f') := by
  induction l with
  | nil => exact h
  | cons x l ih => exact fun s => send_sim Z cd s x.1 x.2 fun s _ => ih s
end E2E.AO
