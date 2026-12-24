import SpongeKem.ReadsN
/-! The parts of the ideal store go together with their copies. -/
namespace E2E.AO
open MM Fields Classical Skel E2E E2E.RO E2E.AK
variable {K : Kem1} (Z : Alt K) (s : ISt K) {α α' : Type} {R : α → α' → Prop}

abbrev Out (r : BA K × ISt K) (r' : BA Z.kem × ISt Z.kem) : Prop := r' = (fA Z r.1, tI Z r.2)
theorem len_tI : (tI Z s).names.length = s.names.length := List.length_map _
theorem name_tI (h : Nat) : (tI Z s).name h = tN Z (s.name h) := by
  simp only [ISt.name, tI, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s.names[h]? <;> rfl
theorem push_tI (n : KN K) : (tI Z s).push (tN Z n) = tI Z (s.push n) := by simp only [ISt.push, tI, List.map_append, List.map_cons, List.map_nil]
theorem give_sim (n : KN K) : SimK Z (Out Z) (s.give n) ((tI Z s).give (tN Z n)) := .ret (by rw [Out, len_tI, push_tI]; rfl)
theorem again_sim (c : K.CT) (n : KN K) : SimK Z (Out Z) (s.again (c, n)) ((tI Z s).again (c, tN Z n)) := .ret (by rw [Out, len_tI, push_tI]; rfl)
theorem opens_tN (n : KN K) : (tN Z n).opens = n.opens := by
  cases n with
  | der k c => cases c <;> rfl
  | _ => rfl
theorem opened_tI (n : KN K) : look (tI Z s).opened (tN Z n) = look s.opened n := (look_tT (inj_N Z) id s.opened n).trans (Option.map_id_apply ..)
theorem priv_tI (n : KN K) (c : KCall K) : look (tI Z s).priv (tN Z n, tK Z c) = look s.priv (n, c) :=
  (look_tT (inj_G Z) id s.priv (n, c)).trans (Option.map_id_apply ..)
theorem ro_tI (c : Call K) : look (tI Z s).ro (tC Z c) = look s.ro c := (look_tT (inj_C Z) id s.ro c).trans (Option.map_id_apply ..)
theorem link_tI (n : KN K) : look (tI Z s).link (tN Z n) = (look s.link n).map fun y => (tN Z y.1, y.2) :=
  look_tT (inj_N Z) (fun y : KN K × Bytes => (tN Z y.1, y.2)) s.link n
theorem names_tI {n : KN K} : tN Z n ∈ (tI Z s).names ↔ n ∈ s.names := mem_map_inj (inj_N Z)
theorem bytes_tI (n : KN K) : (tI Z s).bytes (tN Z n) = s.bytes n := by
  cases n <;> first | rfl | exact opened_tI Z s _
theorem owner_tI (v : Bytes) (c : KCall K) : (tI Z s).owner v (tK Z c) = (s.owner v c).map (tN Z) := by
  simp only [ISt.owner, tI, tT, List.find?_map, Option.map_map, Function.comp_def, opens_tN, kind_tK, id]
theorem root_tI (n : KN K) : (tI Z s).root (tN Z n) = (tN Z (s.root n).1, (s.root n).2) := by
  unfold ISt.root
  rw [link_tI]
  cases look s.link n <;> rfl
theorem vals_tI (l : List (KN K)) : (tI Z s).vals (l.map (tN Z)) = s.vals l := by
  simp only [ISt.vals, List.map_map]
  exact List.map_congr_left fun n _ => congrArg (Option.getD · []) (bytes_tI Z s n)
theorem under_sim (n : KN K) (c : KCall K) {f f'} (h : ∀ s b, SimK Z R (f s b) (f' (tI Z s) b)) :
    SimK Z R (s.under n c f) ((tI Z s).under (tN Z n) (tK Z c) f') :=
  Sim.lazy (inj_G Z) _ s.priv (n, c) fun v τ => h { s with priv := τ } v
theorem call_sim (c : Call K) {f f'} (h : ∀ s b, SimK Z R (f s b) (f' (tI Z s) b)) : SimK Z R (s.call c f) ((tI Z s).call (tC Z c) f') := by
  have a : ∀ b : Big, SimK Z R (if b.y ∈ s.seen then Prog.fail else f { s with ro := (c, b) :: s.ro, seen := b.y :: s.seen } b)
      (if b.y ∈ (tI Z s).seen then Prog.fail else f' { tI Z s with ro := (tC Z c, b) :: (tI Z s).ro, seen := b.y :: (tI Z s).seen } b) :=
    fun b => .ite Iff.rfl (fun _ => .fail) fun _ => h { s with ro := (c, b) :: s.ro, seen := b.y :: s.seen } b
  unfold ISt.call
  rw [ro_tI]
  cases c with
  | pub c =>
    cases look s.ro (.pub c) with
    | some b => exact h s b
    | none => exact .same a
  | key v c =>
    simp only [tC]
    rw [owner_tI]
    cases s.owner v c with
    | some n => exact under_sim Z s n c h
    | none =>
      cases look s.ro (.key v c) with
      | some b => exact h s b
      | none => cases c <;> first | exact .same fun b => h { s with ro := (_, b) :: s.ro } b | exact .same a
theorem key_sim (v : Bytes) (c : KCall K) {f f'} (h : ∀ s b, SimK Z R (f s b) (f' (tI Z s) b)) :
    SimK Z R (s.call (.key v c) f) ((tI Z s).call (.key v (tK Z c)) f') := call_sim Z s (.key v c) h
theorem half_sim (n : KN K) (c : KCall K) {f f'} (h : ∀ s u, SimK Z R (f s u) (f' (tI Z s) (tN Z u))) :
    SimK Z R (s.half n c f) ((tI Z s).half (tN Z n) (tK Z c) f') := by
  cases n with
  | val v => exact key_sim Z s v c fun s x => h s (.val _)
  | _ => exact h s _
theorem asked_tI (o : Option HK) (v : Bytes) :
    (∃ c b, KCall.kind c = o ∧ (Call.key v c, b) ∈ (tI Z s).ro) ↔ ∃ c b, KCall.kind c = o ∧ (Call.key v c, b) ∈ s.ro := by
  refine ⟨fun ⟨c, b, e, m⟩ => ?_, fun ⟨c, b, e, m⟩ => ⟨tK Z c, b, (kind_tK ..).trans e, List.mem_map.2 ⟨_, m, rfl⟩⟩⟩
  obtain ⟨⟨d, x⟩, u, z⟩ := List.mem_map.1 m
  cases d with
  | pub => cases z
  | key w d => cases z; exact ⟨d, _, (kind_tK Z d).symm.trans e, u⟩
theorem met_tI (o : Option HK) (v : Bytes) : (∃ e ∈ (tI Z s).opened, e.2 = v ∧ e.1.opens = o) ↔ ∃ e ∈ s.opened, e.2 = v ∧ e.1.opens = o := by
  refine ⟨fun ⟨e, m, a⟩ => ?_, fun ⟨e, m, a⟩ => ⟨_, List.mem_map.2 ⟨e, m, rfl⟩, a.1, (opens_tN ..).trans a.2⟩⟩
  obtain ⟨x, u, rfl⟩ := List.mem_map.1 m
  exact ⟨x, u, a.1, (opens_tN Z x.1).symm.trans a.2⟩
variable {f : ISt K → KP K α} {f' : ISt Z.kem → KP Z.kem α'}
theorem reveal_sim (l : List (KN K × Bytes)) (h : ∀ s, SimK Z R (f s) (f' (tI Z s))) :
    ∀ s, SimK Z R (ISt.reveal l s f) (ISt.reveal (tT (tN Z) id l) (tI Z s) f') := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    intro s
    refine .ite ?_ (fun _ => .fail) fun _ => ih { s with opened := x :: s.opened }
    dsimp only [id]
    rw [opens_tN, asked_tI, met_tI]
theorem expose_sim (n : KN K) (h : ∀ s, SimK Z R (f s) (f' (tI Z s))) : SimK Z R (s.expose n f) ((tI Z s).expose (tN Z n) f') := by
  unfold ISt.expose
  rw [bytes_tI, root_tI]
  refine .ite Iff.rfl (fun _ => h s) fun _ => .same fun y => ?_
  have e := reveal_sim Z (((s.root n).1, bytesOf y) :: (s.link.filter (·.2.1 = (s.root n).1)).map fun e => (e.1, xorB (bytesOf y) e.2.2)) h s
  refine cast (congrArg (fun l => SimK Z R _ (ISt.reveal l _ f')) ?_) e
  simp only [tT, tI, List.map_cons, List.filter_map, List.map_map, id, Function.comp_def, tN_inj]
theorem exposeAll_sim (l : List (KN K)) (h : ∀ s, SimK Z R (f s) (f' (tI Z s))) :
    ∀ s, SimK Z R (ISt.exposeAll l s f) (ISt.exposeAll (l.map (tN Z)) (tI Z s) f') := by
  induction l with
  | nil => exact h
  | cons n l ih => exact fun s => expose_sim Z s n ih
theorem tie_sim (a b : KN K) {f f'} (h : ∀ s d, SimK Z R (f s d) (f' (tI Z s) d)) :
    SimK Z R (s.tie a b f) ((tI Z s).tie (tN Z a) (tN Z b) f') := by
  unfold ISt.tie
  refine .ite (tN_inj Z) (fun _ => h s _) fun _ => .ite ?_ (fun _ => .same fun d => ?_) fun _ =>
    expose_sim Z s a fun s => expose_sim Z s b fun s => ?_
  · rw [bytes_tI, bytes_tI, link_tI, Option.map_eq_none_iff]
    simp only [tI, tT, List.forall_mem_map, ne_eq, tN_inj]
  · rw [root_tI]
    exact h { s with link := (b, (s.root a).1, xorB (s.root a).2 (bytesOf d)) :: s.link } _
  · rw [bytes_tI, bytes_tI]; exact h s _
theorem tieAll_sim (l : List (KN K × KN K)) : ∀ {f f'}, (∀ s d, SimK Z R (f s d) (f' (tI Z s) d)) →
    ∀ s, SimK Z R (ISt.tieAll l s f) (ISt.tieAll (tT (tN Z) (tN Z) l) (tI Z s) f') := by
  induction l with
  | nil => exact fun h s => h s []
  | cons x l ih => exact fun h s => tie_sim Z s x.1 x.2 fun s d => ih (fun s r => h s (d :: r)) s
theorem zip_tN (a b : List (KN K)) : (a.map (tN Z)).zip (b.map (tN Z)) = tT (tN Z) (tN Z) (a.zip b) := List.zip_map
end E2E.AO
