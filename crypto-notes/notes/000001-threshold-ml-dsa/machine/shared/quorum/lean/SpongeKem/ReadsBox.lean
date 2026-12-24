import SpongeKem.ReadsBoxB
/-! The ideal store goes together with its copy. -/
namespace E2E.AO
open MM Fields Classical Skel E2E E2E.RO E2E.AK
variable {K : Kem1} (Z : Alt K) (cd : Codec)

section
variable (s : ISt K)
abbrev Both (q : BQ K) : Prop := SimK Z (Out Z) (boxI cd false s q) (boxI cd false (tI Z s) (tQ Z q))
theorem encs_tI {i i' n tk x o} (h : @look _ _ i s.encs ((n, tk), x) = o) :
    @look _ _ i' (tI Z s).encs ((tN Z n, tk), x) = o.map fun y => (y.1, tN Z y.2) :=
  h ▸ look_tT (inj_E Z) (i := i) (i' := i') (fun y : K.CT × KN K => (y.1, tN Z y.2)) s.encs ((n, tk), x)
theorem secret_sim (h c) : Both Z cd s (.derive h c) := by
  simp only [Both, boxI, tQ, name_tI]
  generalize s.name h = n
  have a : SimK Z (Out Z) (s.under n c fun s x => s.give (.val (x.take 64))) ((tI Z s).under (tN Z n) (tK Z c) fun s x => s.give (.val (x.take 64))) :=
    under_sim Z s n c fun s x => give_sim Z s (.val _)
  have b : SimK Z (Out Z) (match look s.priv (n, c) with | some x => s.give (.val (x.take 64)) | none => s.give (.der n c))
      (match look (tI Z s).priv (tN Z n, tK Z c) with | some x => (tI Z s).give (.val (x.take 64)) | none => (tI Z s).give (.der (tN Z n) (tK Z c))) := by
    rw [priv_tI]; cases look s.priv (n, c) <;> exact give_sim Z s _
  have d := give_sim Z s (.der n c)
  cases n
  case val v => exact key_sim Z s v c fun s x => len_tK Z c ▸ give_sim Z s (.val _)
  all_goals
    cases c
    case seed => exact a
    case vtag => exact b
    all_goals exact d
theorem eval_sim (h c) : Both Z cd s (.eval h c) := by
  simp only [Both, boxI, tQ, name_tI]
  generalize s.name h = n
  have r : ∀ (s : ISt K) (x : Big), SimK Z (Out Z) (.ret (.big x, s)) (.ret (.big x, tI Z s)) := fun _ _ => .ret rfl
  have a := send_sim Z cd s n c (f' := fun s x => .ret (BA.big x, s)) r
  have b : SimK Z (Out Z) (match look s.priv (n, c) with
        | some x => .ret (.big x, s)
        | none => .coin (unifT Big) fun x => if x.y ∈ s.seen then Prog.fail else
            .ret (.big x, { s with priv := ((n, c), x) :: s.priv, seen := x.y :: s.seen }))
      (match look (tI Z s).priv (tN Z n, tK Z c) with
        | some x => .ret (.big x, tI Z s)
        | none => .coin (unifT Big) fun x => if x.y ∈ (tI Z s).seen then Prog.fail else
            .ret (.big x, { tI Z s with priv := ((tN Z n, tK Z c), x) :: (tI Z s).priv, seen := x.y :: (tI Z s).seen })) := by
    rw [priv_tI]
    cases look s.priv (n, c)
    · exact .same fun x => .ite Iff.rfl (fun _ => .fail) fun _ => .ret rfl
    · exact r ..
  have d := under_sim Z s n c (f' := fun s x => .ret (BA.big x, s)) r
  cases n
  case val v => exact key_sim Z s v c r
  all_goals
    cases c
    case vtag => exact a
    case nonce => exact b
    all_goals exact d
theorem check_sim (h c k tag) : Both Z cd s (.check h c k tag) := by
  simp only [Both, boxI, tQ, name_tI]
  generalize s.name h = n
  have e := priv_tI Z s n c
  cases n
  case val v => exact key_sim Z s v c fun _ _ => .ret rfl
  all_goals exact .ret (by rw [← e]; rfl)
theorem pair_sim (a b i j cx lo hi) : Both Z cd s (.pair a b i j cx lo hi) := by
  simp only [Both, boxI, tQ, name_tI]
  refine half_sim Z s _ (.pair i j cx lo hi) fun s u => ?_
  rw [name_tI]
  refine half_sim Z s _ (.pair j i cx lo hi) fun s v => ?_
  have e := give_sim Z s (if i < j then .pair u v i j cx lo hi else .pair v u j i cx lo hi)
  rw [apply_ite (tN Z)] at e
  cases u
  case val =>
    cases v
    case val => exact give_sim Z s (.val _)
    all_goals exact e
  all_goals exact e
theorem enc_sim (sv tk i j p) : Both Z cd s (.enc sv tk i j p) := by
  simp only [Both, boxI, tQ, name_tI]
  generalize e : look s.encs ((s.name sv, tk), i, j, .inl p) = o
  rw [encs_tI Z s e]
  cases o with
  | some c => exact again_sim Z s c.1 c.2
  | none =>
    refine .ask rfl fun a => ?_
    cases a
    case ct c k =>
      exact .ite (by simp only [tI, List.map_map]; exact Iff.rfl) (fun _ => .fail) fun _ => again_sim Z
        { s with encs := (((s.name sv, tk), i, j, .inl p), (c, .val (bytesOf k))) :: s.encs, made := (p, c, .val (bytesOf k)) :: s.made } c (.val _)
    all_goals exact .fail
theorem dec_sim (p c) : Both Z cd s (.dec p c) := by
  have e : ∀ {X : Type} (l : List X), l.find? (fun _ => false) = none := fun l => List.find?_eq_none.2 fun _ _ => nofun
  simp only [Both, boxI, tQ, Bool.false_eq_true, false_and, decide_false, e]
  refine .ask rfl fun a => ?_
  cases a
  case key k => exact give_sim Z { s with decd := c :: s.decd } (.val _)
  all_goals exact .fail
theorem vkey_sim (th i w l) : Both Z cd s (.vkey th i w l) := by
  simp only [Both, boxI, tQ, name_tI]
  rw [show l.map (fun x => (x.1, tN Z (s.name x.2))) = (l.map fun x => (x.1, s.name x.2)).map (tX Z) by rw [List.map_map]; rfl]
  refine comps_sim Z th i w _ (fun s r => ?_) s
  rw [show KN.vk th i w ((r.map (tX Z)).map (·.1)) ((r.map (tX Z)).map (·.2)) = tN Z (.vk th i w (r.map (·.1)) (r.map (·.2))) by
    simp only [tN_vk, List.map_map]; rfl]
  generalize KN.vk th i w (r.map (·.1)) (r.map (·.2)) = n
  have g : ∀ s : ISt K, SimK Z (Out Z) (ISt.give { s with opened := (n, sumOf (r.map (s.tagOf th i w))) :: s.opened } n) (ISt.give
      { tI Z s with opened := (tN Z n, sumOf ((r.map (tX Z)).map ((tI Z s).tagOf th i w))) :: (tI Z s).opened } (tN Z n)) := fun s => by
    rw [sum_tI]; exact give_sim Z { s with opened := (n, sumOf (r.map (s.tagOf th i w))) :: s.opened } n
  refine .ite (by rw [bytes_tI, names_tI, all_known]) (fun _ => g s) fun _ =>
    .ite (by rw [names_tI, waiting_tI, List.map_eq_nil_iff]) (fun _ => give_sim Z s n) fun _ => ?_
  rw [waiting_tI, ← List.map_cons, List.flatMap_map, funext (secret_tN Z), ← List.map_flatMap]
  exact sendAll_sim Z cd g _ s
theorem seal_sim (sk th i w m hs) : Both Z cd s (.seal sk th i w m hs) := by
  simp only [Both, boxI, tQ, name_tI]
  rw [show hs.map (tI Z s).name = (hs.map s.name).map (tN Z) from (List.map_congr_left fun h _ => name_tI Z s h).trans (List.map_map ..).symm]
  generalize hs.map s.name = l
  generalize s.name sk = n
  have e : (tI Z s).pend.find? (fun e => e.sk = tN Z n ∧ e.m = m ∧ e.hs = l.map (tN Z)) =
      (s.pend.find? fun e => e.sk = n ∧ e.m = m ∧ e.hs = l).map (tPend Z) := by
    refine List.find?_map.trans ?_
    congr 2
    funext e
    exact decide_eq_decide.2 (and_congr (tN_inj Z) (and_congr_right fun _ => List.map_inj_right (inj_N Z)))
  rw [bytes_tI, oldest_tI, e, List.length_map]
  cases s.bytes n with
  | some v => exact exposeAll_sim Z l (fun s => key_sim Z s v (.stream th i w) fun s z => .ret (by rw [vals_tI]; rfl)) s
  | none =>
    cases s.pend.find? fun e => e.sk = n ∧ e.m = m ∧ e.hs = l with
    | some e => cases s.oldest n <;> exact .ret rfl
    | none =>
      cases s.oldest n with
      | none => exact .same fun z => .ret rfl
      | some e =>
        simp only [Option.map_some, Option.map_none, tPend, List.length_map, zip_tN, ← List.map_append]
        refine .ite Iff.rfl (fun _ => tieAll_sim Z _ (fun s d => .ret (by rfl)) s) fun _ => exposeAll_sim Z (e.hs ++ l) (fun s => ?_) s
        exact .ret (by rw [vals_tI, vals_tI]; rfl)
end
theorem box_sim (s : ISt K) (q : BQ K) :
    SimK Z (fun r r' => r' = (fA Z r.1, tI Z r.2)) (boxE Z.enc cd s q) (boxI cd false (tI Z s) (tQ Z q)) := by
  cases q with
  | hash x => exact .same fun _ => .ret rfl
  | ro c => exact call_sim Z s c fun _ _ => .ret rfl
  | ek p => exact .ask rfl fun a => by cases a <;> first | exact .fail | exact .ret rfl
  | mention y => exact .ret rfl
  | tell h => exact .ret (by rw [name_tI]; cases s.name h <;> rfl)
  | hedge p => exact give_sim Z s (.hedge p)
  | derive h c => exact secret_sim Z cd s h c
  | enc sv tk i j p => exact enc_sim Z cd s sv tk i j p
  | dec p c => exact dec_sim Z cd s p c
  | pair a b i j cx lo hi => exact pair_sim Z cd s a b i j cx lo hi
  | eval h c => exact eval_sim Z cd s h c
  | check h c n t => exact check_sim Z cd s h c n t
  | vkey th i w l => exact vkey_sim Z cd s th i w l
  | sum sk b => exact .ret (by rw [name_tI, bytes_tI]; rfl)
  | encTo sv tk i j e =>
    simp only [boxE, boxI, tQ, name_tI]
    generalize u : look s.encs ((s.name sv, tk), i, j, .inr e) = o
    rw [encs_tI Z s u]
    cases o with
    | some c => exact again_sim Z s c.1 c.2
    | none =>
      exact .coin (Z.enc e) (fun _ => Dist.E_map ..) fun m => again_sim Z { s with
        encs := (((s.name sv, tk), i, j, .inr e), ((Z.enc e m).1, .val (bytesOf (Z.enc e m).2))) :: s.encs } _ (.val _)
  | _ => exact seal_sim Z cd s ..
end E2E.AO
