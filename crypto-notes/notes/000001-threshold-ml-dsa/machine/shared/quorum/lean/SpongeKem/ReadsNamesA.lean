import SpongeKem.ReadsN
/-! The parts of the store with names go together with their copies. -/
namespace E2E.AO
open MM Fields Classical Skel E2E E2E.RO E2E.AK E2E.SB
variable {K : Kem1} (Z : Alt K) (s : NSt K)

theorem cls_t (c) : cls (tK Z c) = cls c := by cases c <;> rfl
theorem ctOf_t (c) : ctOf (tK Z c) = ctOf c := by cases c <;> rfl
theorem tree_t (c) : treeCall (tK Z c) ↔ treeCall c := by cases c <;> exact Iff.rfl
theorem head_t (c) : runCall (tK Z c) ∨ seedCall (tK Z c) ↔ runCall c ∨ seedCall c := by cases c <;> exact Iff.rfl
theorem apart_t (c) : apartC (tC Z c) ↔ apartC c := by rcases c with _ | ⟨_, c⟩ <;> first | exact Iff.rfl | (cases c <;> exact Iff.rfl)
theorem ncls_t (n) : ncls (tN Z n) = ncls n := by
  cases n with
  | der n c => cases c <;> rfl
  | _ => rfl
theorem jv_t (n) : boxN.jv (tN Z n) = boxN.jv n := by cases n <;> rfl
theorem under_t (p) : ∀ n, Under p (tN Z n) ↔ Under p n
  | .der n _ => under_t p n
  | .val _ | .base _ | .hedge _ | .pair .. | .vk .. => Iff.rfl
theorem nameN_t (h) : (tNS Z s).name h = tN Z (s.name h) := by
  simp only [NSt.name, tNS, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s.names[h]? <;> rfl
theorem lenN_t : (tNS Z s).names.length = s.names.length := List.length_map _
theorem pushN_t (n) : (tNS Z s).push (tN Z n) = tNS Z (s.push n) := by simp only [NSt.push, tNS, List.map_append, List.map_cons, List.map_nil]
theorem opn_t (m) : look (tNS Z s).opn m = (look s.opn m).map (fM Z) := look_tT (c := id) (fun _ _ h => h) ..
theorem lab_t (n) : look (tNS Z s).lab (tN Z n) = look s.lab n := (look_tT (inj_N Z) ..).trans Option.map_id'
theorem memo_t (n) : look (tNS Z s).memo (tN Z n) = (look s.memo n).map (tN Z) := look_tT (inj_N Z) ..
theorem cn_t (n c) : look (tNS Z s).cn (tN Z n, tK Z c) = look s.cn (n, c) := (look_tT (inj_G Z) id s.cn (n, c)).trans Option.map_id'
theorem rows_t (n c) : (tN Z n, tK Z c) ∈ (tNS Z s).rows ↔ (n, c) ∈ s.rows := mem_map_inj (inj_G Z) (x := (n, c))
theorem names_t (n) : tN Z n ∈ (tNS Z s).names ↔ n ∈ s.names := mem_map_inj (inj_N Z)
theorem keyOf_t (u) : (tNS Z s).keyOf (tN Z u) = s.keyOf u := by
  cases u with
  | base m => show ((look (tNS Z s).opn m).map _).getD [] = ((look s.opn m).map _).getD []; rw [opn_t, Option.map_map]; rfl
  | _ => rfl
theorem find_t {X X' : Type} (f : X → X') (l : List X) {p : X → Prop} {p' : X' → Prop} {i : DecidablePred p} {i' : DecidablePred p'}
    (h : ∀ x, p' (f x) ↔ p x) : ((l.map f).find? fun x => @decide _ (i' x)) = (l.find? fun x => @decide _ (i x)).map f := by
  rw [List.find?_map]
  exact congrArg (fun g => (List.find? g l).map f) (funext fun x => decide_eq_decide.2 (h x))
theorem pslot_t (v c) : (tNS Z s).pslot v (tK Z c) = tSl Z (s.pslot v c) := by
  unfold NSt.pslot
  rw [show (tNS Z s).opn = s.opn.map fun e => (e.1, fM Z e.2) from rfl,
    find_t (p := fun e => bytesOf e.2.k = v ∧ (.base e.1, c) ∈ s.rows) _ _ fun e => and_congr_right' (rows_t Z s (.base e.1) c)]
  cases s.opn.find? _ <;> rfl
theorem hslot_t (u c) : (tNS Z s).hslot (tN Z u) (tK Z c) = tSl Z (s.hslot u c) := by
  unfold NSt.hslot
  by_cases h : (u, c) ∈ s.rows
  · rw [if_pos h, if_pos ((rows_t ..).2 h)]; rfl
  · rw [if_neg h, if_neg fun x => h ((rows_t ..).1 x), keyOf_t, pslot_t]
theorem parts_t (n) : (tNS Z s).parts (tN Z n) = (s.parts n).map (tSl Z) := by
  cases n with
  | pair u v i j cx lo hi => exact congr (congrArg _ (hslot_t Z s u (.pair i j cx lo hi))) (congrArg (· :: []) (hslot_t Z s v (.pair j i cx lo hi)))
  | _ => rfl
theorem shut_t (u) : (tNS Z s).Shut (tN Z u) ↔ s.Shut u :=
  exists_congr fun m => and_congr (tN_inj Z (y := .base m)) (by rw [opn_t, Option.map_eq_none_iff])
theorem hot_t : ∀ n, (tNS Z s).Hot (tN Z n) ↔ s.Hot n
  | .der n _ => hot_t n
  | .pair u v .. => and_congr (not_congr (shut_t Z s u)) (not_congr (shut_t Z s v))
  | .val _ | .base _ | .hedge _ | .vk .. => Iff.rfl
theorem findLab_t (v : Bytes) (k : HK) : ((tNS Z s).lab.find? fun e => e.2 = v ∧ ncls e.1 = some k) =
    (s.lab.find? fun e => e.2 = v ∧ ncls e.1 = some k).map fun e => (tN Z e.1, e.2) :=
  find_t (fun e : KN K × Bytes => (tN Z e.1, e.2)) _ fun e => by rw [ncls_t]

variable {Z s} {α α' : Type} {R : α → α' → Prop} {halt : NP K α} {halt' : NP Z.kem α'}
theorem sask_sim {q q'} {f f'} (r : rqN Z (.inl q) (.inl q')) (h : ∀ b, SimN Z R (f b) (f' b)) : SimN Z R (sask q f) (sask q' f') :=
  .ask r fun a => by cases a <;> first | exact h _ | exact .fail
theorem show_sim (j) {f f'} (h : ∀ b, SimN Z R (f b) (f' b)) : SimN Z R (sask (.show j) f) (sask (.show (tSl Z j)) f') := sask_sim rfl h
theorem kask_sim (q) {f f'} (h : ∀ a, SimN Z R (f (bOA Z a)) (f' a)) : SimN Z R (kask q f) (kask (tOQ Z q) f') :=
  .ask rfl fun a => by cases a <;> first | exact h _ | exact .fail
theorem mark_sim (k v) {f f'} (h : ∀ s, SimN Z R (f s) (f' (tNS Z s))) : SimN Z R (mark s k v f) (mark (tNS Z s) k v f') :=
  sask_sim trivial fun _ => sask_sim trivial fun _ => h { s with ks := (k, v) :: s.ks }
theorem born_sim (n n') {f f'} (h : SimN Z R (f s) (f' (tNS Z s))) : SimN Z R (born s n f) (born (tNS Z s) n' f') :=
  sask_sim trivial fun _ => sask_sim trivial fun _ => h
section
variable {f : NSt K → Big → NP K α} {f' : NSt Z.kem → Big → NP Z.kem α'} (h : ∀ s b, SimN Z R (f s b) (f' (tNS Z s) b))
include h
theorem plain_sim (c) : SimN Z R (plainN s c f) (plainN (tNS Z s) (tC Z c) f') :=
  .ite (apart_t Z c) (fun _ => sask_sim trivial fun _ => sask_sim trivial fun _ => show_sim (.plain c) (h { s with apart := c :: s.apart }))
    fun _ => show_sim (.plain c) (h s)
theorem whole_sim (n c) : SimN Z R (wholeN s n c (f s)) (wholeN (tNS Z s) (tN Z n) (tK Z c) (f' (tNS Z s))) := by
  unfold wholeN
  rw [cn_t]
  cases look s.cn (n, c) with
  | some m =>
    dsimp only
    rw [opn_t, Option.map_map]
    exact show_sim (.junk n c) fun _ => h ..
  | none => exact show_sim (.row n c) fun _ => .ite (head_t Z c) (fun _ => show_sim (.junk n c) fun _ => h ..) fun _ => h ..
variable (o : SimN Z R halt halt')
include o
theorem callN_sim (c) : SimN Z R (callN halt s c f) (callN halt' (tNS Z s) (tC Z c) f') := by
  cases c with
  | pub c => exact plain_sim h (.pub c)
  | key v d =>
    simp only [callN, tC]
    rw [cls_t, ctOf_t]
    cases cls d with
    | some k =>
      dsimp only
      rw [findLab_t]
      cases s.lab.find? _ with
      | some e => exact whole_sim h e.1 d
      | none => exact mark_sim k v fun _ => plain_sim h (.key v d)
    | none =>
      cases ctOf d with
      | none => exact plain_sim h (.key v d)
      | some ct =>
        dsimp only
        rw [pslot_t]
        cases s.pslot v d with
        | plain c => exact kask_sim (.test ct v) fun a => by cases a <;> first | exact o | exact plain_sim h (.key v d)
        | _ => exact sask_sim rfl (h s)
theorem at_sim (k c) : SimN Z R (atN halt s k c f) (atN halt' (tNS Z s) k (tK Z c) f') := by
  unfold atN
  rw [nameN_t]
  cases s.name k with
  | val v => exact callN_sim h o (.key v c)
  | _ => exact sask_sim rfl (h s)
end
theorem head_sim (n c) {f f'} (h : ∀ v, SimN Z R (f v) (f' v)) : SimN Z R (headN n c f) (headN (tN Z n) (tK Z c) f') :=
  show_sim (.row n c) fun _ => sask_sim trivial fun _ => h _
theorem halfN_sim (o : SimN Z R halt halt') (u c) {f f'} (h : ∀ s v, SimN Z R (f s v) (f' (tNS Z s) v)) :
    SimN Z R (halfN halt s u c f) (halfN halt' (tNS Z s) (tN Z u) (tK Z c) f') := by
  unfold halfN
  rw [keyOf_t]
  exact .ite (shut_t Z s u) (fun _ => sask_sim trivial fun _ => h { s with rows := (u, c) :: s.rows } []) fun _ =>
    callN_sim (fun _ _ => h ..) o (.key (s.keyOf u) c)
theorem tags_sim (o : SimN Z R halt halt') (th i w) : ∀ (l s) {f f'}, (∀ s v, SimN Z R (f s v) (f' (tNS Z s) v)) →
    SimN Z R (tagsN halt th i w l s f) (tagsN halt' th i w l (tNS Z s) f')
  | [], _, _, _, h => h ..
  | x :: l, _, _, _, h => at_sim (fun s a => tags_sim o th i w l s fun t r => h t (a.take 64 :: r)) o x.2 (.vtag x.1 i th w)
theorem shows_sim : ∀ (l) {f f'}, (∀ v, SimN Z R (f v) (f' v)) → SimN Z R (showAll l f) (showAll (l.map (tSl Z)) f')
  | [], _, _, h => h _
  | j :: l, _, _, h => show_sim j fun _ => shows_sim l fun _ => h _
theorem label_sim {f f'} (h : ∀ s, SimN Z R (f s) (f' (tNS Z s))) :
    ∀ l s, SimN Z R (labelAll l s f) (labelAll (l.map (tN Z)) (tNS Z s) f')
  | [], _ => h _
  | n :: l, s => by
    rw [List.map_cons, labelAll, labelAll, parts_t, lab_t, ncls_t]
    exact .ite (and_congr_left' (hot_t Z s n)) (fun _ => shows_sim _ fun v => .ite Iff.rfl (fun _ => .fail) fun _ =>
      label_sim h l { s with lab := (n, v) :: s.lab }) fun _ => label_sim h l s
end E2E.AO
