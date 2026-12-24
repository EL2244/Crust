import Common.Hops.Proof.LawComp
import MoulinMajority.Adaptive.Counted.Witness.Walk
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Met
import MoulinMajority.Adaptive.OnBytes.Witness.Run.Top
/-! # A program that asks for no challenge is no solver against ML-KEM -/
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness.KemIdle
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open Cost.Data (code)
open MoulinMajority.Adaptive.Witness (three three_members)
open MoulinMajority.Adaptive.OnBytes.Witness (fell fall_yes)
open MoulinMajority.Adaptive.OnBytes.Witness.Run (kit places_eq)
open MoulinMajority.ByteMove.Run (keyTask)
variable {G : Setup} {α β γ : Type}

/-- On each path the first call asks for a challenge. -/
def Must : Prog (ManyKeys.Ask Unit) Kem.Asked β → Prop | .ret _ => False | .draw _ k => ∀ b, Must (k b) | .ask x _ => x = .enc ()
/-- The host that records whether a challenge was asked for. -/
def seen : (z : ManyKeys.Ask Unit) → Bool → PMF (Kem.Asked z × Bool) | .enc _, _ => .pure (none, true) | .dec .., b => .pure (none, b)
theorem stays : ∀ p : Prog (ManyKeys.Ask Unit) Kem.Asked β, ∀ r ∈ (lawWith seen p true).support, r.2 = true
  | .ret a, r, h => by simp [lawWith] at h; simp [h]
  | .draw l k, r, h => let ⟨b, _, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; stays (k b) r h
  | .ask (.enc _) k, r, h | .ask (.dec ..) k, r, h => by simp only [lawWith, seen, PMF.pure_bind] at h; exact stays _ r h
theorem Must.seen : ∀ {p : Prog (ManyKeys.Ask Unit) Kem.Asked β}, Must p → ∀ r ∈ (lawWith seen p false).support, r.2 = true
  | .draw l k, u, r, h => let ⟨b, _, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; (u b).seen r h
  | .ask _ k, rfl, r, h => by simp only [lawWith, KemIdle.seen, PMF.pure_bind] at h; exact stays _ r h
theorem unseen : ∀ p : Prog (ManyKeys.Ask Unit) Kem.Asked β, Law.Calls (· matches .enc _) p 0 → ∀ r ∈ (lawWith seen p false).support, r.2 = false
  | .ret a, _, r, h => by simp [lawWith] at h; simp [h]
  | .draw l k, c, r, h => let ⟨b, m, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; unseen (k b) (c b m) r h
  | .ask (.enc _) _, c, _, _ => absurd c.1 (Nat.not_succ_le_zero 0)
  | .ask (.dec ..) k, c, r, h => by simp only [lawWith, seen, PMF.pure_bind] at h; exact unseen _ (c.2 _) r h
theorem wire_run (k : Kit G) (B : ByteAdversary G α) (pk) : (wire k α).run B pk = Prod.fst <$> (B pk).serve (Wires.answer k) { pk := pk } := by
  have up {γ δ : Type} (p : Prog (Vault G) Vault.Reply γ) (f : γ → Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing) δ) (T) :
      ((p.via fun y => .ask (.inl y) .ret).bind f).serve (Common.keeps (wire k α).ν) T = p.bind fun a => (f a).serve (Common.keeps (wire k α).ν) T := by
    induction p with
    | ret => rfl
    | draw q _ ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x _ ih => exact congrArg (Prog.ask x) (funext ih)
  suffices h : ∀ (q : Prog (ByteMove G) ByteMove.Reply α) w T, Prod.fst <$> (q.serve (wire k α).host w >>= fun r => (wire k α).last r.1 r.2).serve
    (Common.keeps (wire k α).ν) T = Prod.fst <$> q.serve (Wires.answer k) w from h _ _ _
  intro q
  induction q with
  | ret => exact fun _ _ => rfl
  | draw q _ ih => exact fun w T => congrArg (Prog.draw q) (funext fun b => ih b w T)
  | ask x f ih =>
    intro w T
    refine (congrArg (fun p => Prod.fst <$> Prog.serve _ p T) (Law.bind_assoc ..)).trans ((congrArg (Prod.fst <$> ·) (up ..)).trans ?_)
    exact (Law.bind_assoc ..).trans ((congrArg _ (funext fun r : _ × Wires G => ih r.1 r.2 T)).trans (Law.bind_assoc ..).symm)

/-- The layers of the solver below the wire, for the pair of the hosts 0 and 1. -/
abbrev below := (vault false (Party three → Bytes) Win).comp ((core (Solvers.mute (α := Win))).comp ((safe kit false).comp (toKem kit (0, 1))))
/-- Above these layers in the state m, with the private table T, the program p leads to a call for a challenge. -/
def Goes (p : Prog (Vault three) Vault.Reply Win) (m : below.σ) (T : Common.Tab below.V) : Prop :=
  Must (Prod.fst <$> (p.serve below.host m >>= fun r => below.last r.1 r.2).serve (Common.keeps below.ν) T)
section
variable {x : Vault three} {f : x.Reply → Prog (Vault three) Vault.Reply Win} {m m' : below.σ} {T : Common.Tab below.V}
theorem goes_at {q} (e : below.host x m = q) (h : Must (Prod.fst <$> ((q.bind fun r => (f r.1).serve below.host r.2) >>=
    fun r => below.last r.1 r.2).serve (Common.keeps below.ν) T)) : Goes (.ask x f) m T := by subst e; exact h
theorem goes_ret {r} (e : below.host x m = .ret (r, m')) (h : Goes (f r) m' T) : Goes (.ask x f) m T := goes_at e h
theorem goes_enc {q} (e : below.host x m = .ask (.inl (.enc ())) q) : Goes (.ask x f) m T := goes_at e rfl
theorem goes_ask {z} {g : below.V z → x.Reply} (e : below.host x m = .ask (.inr z) fun v => .ret (g v, m)) :
    (T z = none → (∀ v, Goes (f (g v)) m (update T z (some v))) → Goes (.ask x f) m T) ∧ ∀ v, T z = some v → Goes (f (g v)) m T → Goes (.ask x f) m T :=
  ⟨fun n h => goes_at e (by simp only [Prog.bind, bind, Prog.serve, Common.keeps, n]; exact h),
    fun v n h => goes_at e (by simp only [Prog.bind, bind, Prog.serve, Common.keeps, n]; exact h)⟩
end
/-- The committee, with a key of the adversary at the third place. -/
def roster (pk : Party three → Bytes) : Bytes :=
  [3, 3, 97] ++ ((pk 0).take 1568 ++ ((pk 1).take 1568 ++ (List.replicate 1568 2 ++ List.replicate 96 0)))
/-- Host 2 falls. The adversary writes the committee, asks for its hash and starts a key generation at host 0. -/
def foe : Adversary three Win := fun pk => .ask (.fall 2) fun _ => .ask (.committee 0 (roster pk)) fun _ =>
  .ask (.hash (encode [label "cohort", roster pk])) fun v => .ask (.start 0 (encode (keyTask (List.ofFn v)))) fun _ => .ret (.shareModQ 0 0)

variable {z : Stand three} {s : Safe three} {r : Ring three} {y : Bytes} {l : List PairPoint}
/-- A state below the wire in which the solver has not stopped. -/
abbrev at' (z : Stand three) (s : Safe three) (r : Ring three) (y : Bytes) (l : List PairPoint) : below.σ := ((), z, s, r, y, l, false)
/-- The point of the private table that answers the hash. -/
abbrev spot (d : Bytes) : below.Z := .inr (.inr (.inl (.inl (.hash d))))
theorem host_hash (d) (m : below.σ) : below.host (.sec (.hash d)) m = .ask (.inr (spot d)) fun v => .ret (List.ofFn v, m) := rfl
theorem host_ask (d) (m : below.σ) : below.host (.sec (.ask (.hash d))) m = .ask (.inr (spot d)) fun v => .ret (v, m) := rfl
theorem host_count (m : below.σ) : below.host .count m = .ret (m.2.1.w.runs.length, m) := rfl
theorem host_source (h) : ∃ s', below.host (.sec (.source h)) (at' z s r y l) = .ret ((), at' z s' r y l) ∧ s'.owner = some h := ⟨_, rfl, rfl⟩
/-- The program begins with a call for a challenge. -/
def Opens {Z : Type} {V : Z → Type} (p : Prog (ManyKeys.Ask Unit ⊕ Z) (Two Kem.Asked V) β) : Prop := ∃ q, p = .ask (.inl (.enc ())) q
theorem Opens.bind {Z : Type} {V : Z → Type} {p : Prog _ (Two Kem.Asked V) β} {f : β → Prog _ _ γ} : Opens p → Opens (p.bind f) := by
  rintro ⟨_, rfl⟩; exact ⟨_, rfl⟩
theorem Opens.right {Z Z₀ : Type} {V : Z → Type} {V₀ : Z₀ → Type} {p : Prog _ (Two Kem.Asked V) β} : Opens p → Opens (right (V₀ := V₀) p) := by
  rintro ⟨_, rfl⟩; exact ⟨_, rfl⟩
theorem host_enc (o : s.owner = some 0) (u : r.May kit 0 1) : Opens (below.host (.sec (.enc (.inl 1))) (at' z s r y l)) := by
  have e : Opens ((toKem kit (0, 1)).host (.enc 0 1 none) (r, y, l, false)) := by
    simp only [toKem, Ring.step, if_pos u, Bool.false_eq_true, reduceCtorEq, or_self, if_false, if_true]
    exact ⟨_, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := s
  cases o
  exact .bind (.bind (.right (.bind (.bind (.right (.bind (.bind (.right e))))))))
theorem host_fall (x) : below.host (.fall 2 [2] ∅ []) (at' .init {} { seeds := x } y []) =
    .ret ((⟨x 2, [], [], []⟩, [(2, [], [])]), at' (Stand.without .init 2) {} { seeds := x, down := [2] } y []) := by
  have may : (Stand.init : Stand three).May 2 := ⟨notMem_empty _, fun ρ => by
    rw [MoulinMajority.Adaptive.Witness.three_f]; exact (card_le_card inter_subset_right).trans_eq rfl⟩
  have c : ((safe kit false).comp (toKem kit (0, 1))).host (.fall 2 [] []) ({}, { seeds := x }, y, [], false) =
      .ret (⟨x 2, [], [], []⟩, {}, { seeds := x, down := [2] }, y, [], false) := by
    have : ¬ (false = true ∨ (RingCall.fall 2 : RingCall three) = .fall 0 ∨ (RingCall.fall 2 : RingCall three) = .fall 1) := by simp
    show _ <$> Prog.bind (right (ite _ _ _)) _ = _
    erw [if_neg this]; rfl
  have d : Vault.answer false (.fall (2 : Party three) [2] ∅ []) =
      .ask (.inl (.fall 2)) fun y => .ask (.inr (.fall 2 [] [])) fun u => .ret (u, [(2, y.online, y.stored)]) := by
    simp only [Vault.answer, List.mapM_cons, List.mapM_nil]; rfl
  show _ <$> Prog.serve _ (_ <$> Prog.via _ (Vault.answer false (.fall (2 : Party three) [2] ∅ []))) _ = _
  rw [d]
  show _ <$> Prog.bind (right (_ <$> Prog.bind (right (((safe kit false).comp (toKem kit (0, 1))).host (.fall 2 [] []) _)) _)) _ = _
  rw [c]
  exact congrArg (fun u : Held three × Stand three => Prog.ret ((_, [(2, u.1.online, u.1.stored)]), at' u.2 _ _ y [])) (if_pos may)
theorem host_start : ∃ b z', below.host (.start 0 (.keygen 0)) (at' (Stand.without .init 2) s r y l) = .ret (.sent b, at' z' s r y l) := by
  have a : ∃ b z', StepCall.answer (.move (.start 0 (.keygen 0))) (Stand.without (.init : Stand three) 2) = .ret (.sent b, z') := by
    refine ⟨_, _, (congrArg (_ <$> StateT.run · _) (if_pos ⟨⟨subset_rfl, ⟨0, by decide⟩, by decide, trivial⟩, ?_, by decide, rfl⟩)).trans rfl⟩
    simp [Task.parties, MoulinMajority.Adaptive.Witness.corrupt_at, Stand.fallen, Stand.without, Stand.init, three_members]
  obtain ⟨b, z', a⟩ := a
  refine ⟨b, z', ?_⟩
  show _ <$> Prog.bind (right (_ <$> Prog.serve _ (Prog.via _ (StepCall.answer (.move (.start 0 (.keygen 0))) (Stand.without (.init : Stand three) 2))) _)) _ = _
  rw [a]; rfl

theorem need_ok {P : Prop} (h : P) {f : Unit → W G β} : need' P >>= f = f () := by rw [need', if_pos h, pure_bind]
theorem encode_short (hy : y.length = 64) : (encode (keyTask y)).length < 2 ^ 11 := by
  refine (MoulinMajority.Byte.encode_length_le _ fun p m => MoulinMajority.Byte.small_lt ?_).trans_lt ?_
  · simp only [keyTask, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hy, MoulinMajority.ByteMove.Run.version, text, counted, le]
  · simp [keyTask, hy, MoulinMajority.ByteMove.Run.version, text, counted, le]
variable {pk : Party three → Bytes} {w : Wires three} (h0 : (pk 0).length = 1568) (h1 : (pk 1).length = 1568)
include h0 h1
theorem cells : let key (p : ℕ) := ((roster pk).drop (3 + 1568 * p)).take 1568
    key 0 = pk 0 ∧ key 1 = pk 1 ∧ key 2 = List.replicate 1568 2 ∧ (roster pk).length = 3 + 1568 * 3 + 96 := by
  have a : (List.replicate 1568 (2 : Fin 256)).length = 1568 := List.length_replicate
  have b : (List.replicate 96 (0 : Fin 256)).length = 96 := List.length_replicate
  rw [roster, List.take_of_length_le h0.le, List.take_of_length_le h1.le]
  generalize List.replicate 1568 (2 : Fin 256) = u at a ⊢; generalize List.replicate 96 (0 : Fin 256) = v at b ⊢
  simp [List.drop_append, List.drop_eq_nil_of_le, h0, h1, a, b]
theorem wire_committee (z0 : (pk 0).getLast? = some 0) (z1 : (pk 1).getLast? = some 1) :
    act kit (.committee 0 (roster pk)) (fell kit { pk := pk } 2) = .ask (.sec (.hash (encode [label "cohort", roster pk]))) fun y =>
      .ret (some [], { fell kit { pk := pk } 2 with committees := [(0, roster pk, y)] }) := by
  obtain ⟨k0, k1, k2, len⟩ := cells h0 h1
  have z2 : (List.replicate 1568 (2 : Fin 256)).getLast? = some 2 := List.getLast?_replicate.trans rfl
  have ne {a b : Bytes} {i j} (u : a.getLast? = some i) (v : b.getLast? = some j) (c : i ≠ j := by decide) : a ≠ b := fun e => c (Option.some.inj (u.symm.trans (e ▸ v)))
  have f : (fell kit { pk := pk } 2).fallen = {2} := (empty_union _).trans (places_eq 2)
  refine congrArg (Prog.ask _) (funext fun y => ?_)
  show (need' _ >>= _ : W three Bytes) _ = _
  rw [need_ok]
  · rfl
  rw [three_members, f, show #(univ : Finset (Party three)) = 3 from rfl]
  refine ⟨rfl, len, ?_, List.not_mem_nil, fun _ => nofun, fun j _ => ?_⟩
  · simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil, k0, k1, k2]
    simp [ne z0 z1, ne z0 z2, ne z1 z2, -List.reduceReplicate]
  · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
    exacts [(if_neg (by decide)).mpr k0, (if_neg (by decide)).mpr k1, (if_pos (by decide)).mpr fun i hi => k2.trans_ne <| by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by revert i; decide
      exacts [ne z2 z0, ne z2 z1]]
theorem wire_start (hy : y.length = 64) (c : w.committees = [(0, roster pk, y)]) (f : w.fallen = {2}) :
    ∃ K : ℕ → Response three → _, startRun kit 0 (encode (keyTask y)) w = (.ask .count fun c => .ask (.start 0 (.keygen 0)) (K c)) ∧
      ∀ c b, ∃ K', K c (.sent b) = .ask (.sec (.source 0)) fun _ => .ask (.sec (.enc (.inl 1))) K' := by
  unfold startRun
  show ∃ K : ℕ → Response three → _, (match decodeParts (encode (keyTask y)) with | some parts@(version :: [kind] :: [K] :: committee :: listed :: name :: more) => _ | _ => _ : W three Bytes) w = _ ∧ _
  rw [MoulinMajority.Byte.decode_encode _ (MoulinMajority.Byte.small_lt (encode_short hy))]
  unfold keyTask
  have all : ({i ∈ three.members 0 | (counted [1, 2, 3]).tail.contains (Fin.ofNat 256 (three.point i))} : Finset _) = univ := by rw [three_members]; decide
  have srt : (univ : Finset (Party three)).sort (· ≤ ·) = [0, 1, 2] := (Fin.sort_univ _).trans (by decide)
  simp only [c, List.find?_cons, decide_true, Option.map_some, all, srt, three_members]
  show ∃ K : ℕ → Response three → _, (need' _ >>= _ : W three Bytes) w = _ ∧ _
  rw [need_ok (by decide), pure_bind, need_ok (by rfl)]
  refine ⟨_, rfl, fun n b => ?_⟩
  have to' : (([.nonces, .ciphertexts (Task.keygen 0).partyList (Task.keygen 0).partyList] : List (Field three)).filter
      (0 ∈ ·.senders (.keygen 0))).flatMap (·.targets (.keygen 0) 0) = [1, 2] := by
    simp [Field.senders, Field.targets, Task.partyList, Task.parties, three_members, srt]
  show ∃ K', (Prog.ask _ fun _ => (List.mapM _ (List.flatMap _ (List.filter _ [_, _])) >>= _ : W three Bytes) w) = _
  rw [to', List.mapM_cons, need_ok]
  · erw [if_neg (by rw [f]; decide)]
    exact ⟨_, rfl⟩
  · exact (congrArg List.length (cells h0 h1).2.1).trans h1
omit h0 h1
theorem goes_first (B) (i : Unit → Bytes) (h : ∀ x, Goes (B (update (fun h => (kit.K.gen (x h)).1) 1 (i ()))) (at' .init {} { seeds := x } (i ()) []) fun _ => none) :
    Must (below.run B i) := h
attribute [local irreducible] Goes
theorem must : Must ((Solvers.kemSolver kit Win (0, 1)).run (onWire foe) fun _ => List.replicate 1568 1) := by
  rw [Hop.run_comp]
  refine goes_first _ _ fun x => ?_
  set pk : Party three → Bytes := update (fun h => (kit.K.gen (x h)).1) 1 (List.replicate 1568 1)
  have h0 : (pk 0).length = 1568 := List.length_append.trans (by rw [List.length_ofFn, List.length_replicate])
  have h1 : (pk 1).length = 1568 := List.length_replicate
  rw [wire_run]
  show Goes (_ <$> Prog.bind (fallHost kit 2 _) _) _ _
  rw [fall_yes _ _ _ ⟨rfl, notMem_empty _, fun ρ => by
    rw [places_eq, MoulinMajority.Adaptive.Witness.three_f]; exact (card_le_card inter_subset_right).trans_eq rfl⟩, places_eq, sort_singleton]
  refine goes_ret (host_fall x) ?_
  show Goes (_ <$> Prog.bind (act kit (.committee 0 (roster pk)) _) _) _ _
  rw [wire_committee h0 h1 (List.getLast?_append.trans (by rw [List.getLast?_replicate]; rfl)) (List.getLast?_replicate.trans rfl)]
  refine (goes_ask (host_hash _ _)).1 rfl fun v => (goes_ask (host_ask _ _)).2 v (update_self ..) ?_
  obtain ⟨K, e, u⟩ := wire_start (y := List.ofFn v) (w := { fell kit { pk := pk } 2 with committees := [(0, roster pk, List.ofFn v)] }) h0 h1
    List.length_ofFn rfl ((empty_union _).trans (places_eq 2))
  show Goes (_ <$> Prog.bind (startRun kit 0 (encode (keyTask (List.ofFn v))) _) _) _ _
  rw [e]
  obtain ⟨b, z, e⟩ := host_start
  refine goes_ret (host_count _) (goes_ret e ?_)
  obtain ⟨K', u⟩ := u _ b
  show Goes (_ <$> Prog.bind (K _ (.sent b)) _) _ _
  rw [u]
  obtain ⟨s, e, o⟩ := host_source 0
  exact goes_ret e (goes_enc (host_enc o ⟨mem_univ _, rfl, by simp, by simp, by exact Nat.succ_pos 127⟩).choose_spec)
theorem brief {x : MoulinMajority.Counted.Caps} (hM : 3 ≤ x.M) (hB : 2 ^ 20 ≤ x.B) : Brief x foe := by
  have short (z : Call three) (h : (code z).size ≤ 2 ^ 20) {n} : (decide (!z.isOra ∧ x.B < (code z).size)).toNat ≤ n := by
    rw [decide_eq_false fun c => by omega]; exact Nat.zero_le _
  refine ⟨fun _ => ⟨by show 1 ≤ _; omega, fun _ => ⟨by show 1 ≤ _ - 1; omega, fun _ => ⟨Nat.zero_le _, fun _ => ⟨by show 1 ≤ _ - 1 - 1 - 0; omega, fun _ => trivial⟩⟩⟩⟩,
    fun pk => ⟨⟨short _ (by decide), fun _ => ⟨short _ ?_, fun _ => ⟨by simp [Call.isOra, Call.kind], fun v => ⟨short _ ?_, fun _ => trivial⟩⟩⟩⟩,
      le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => Adaptive.Counted.Witness.out_small.trans (by omega)⟩⟩⟩⟩⟩
  · have : (roster pk).length ≤ 3 + (1568 + (1568 + (1568 + 96))) := by
      simp only [roster, List.length_append, List.length_replicate]
      gcongr <;> first | rfl | exact List.length_take_le ..
    show Nat.size 2 + 1 + (Nat.size 0 + 1 + (code (roster pk)).size + 1) + 1 ≤ _
    rw [Met.bytes_size', show Nat.size 2 = 2 from rfl, Nat.size_zero]; omega
  · have := encode_short (y := List.ofFn v) List.length_ofFn
    show Nat.size 4 + 1 + (Nat.size 0 + 1 + (code (encode (keyTask (List.ofFn v)))).size + 1) + 1 ≤ _
    rw [Met.bytes_size', show Nat.size 4 = 3 from rfl, Nat.size_zero]; omega
theorem _root_.MoulinMajority.Adaptive.OnBytes.Counted.Witness.kem_idle_fails : KemIdleFails := by
  refine ⟨three, kit, MoulinMajority.Counted.Witness.sampler, foe, (0, 1), mem_univ _, fun M hM B hB => ⟨given_plain ⟨MoulinMajority.Adaptive.Witness.three_fit, le_rfl,
    MoulinMajority.Counted.Witness.samples, ?_, fun j => (Nat.div_le_self ..).trans_lt (j.2.trans (by decide)), fun _ => by show 3 < _; decide, Nat.zero_le _⟩
    OnBytes.Witness.Run.kit_ok rfl (by decide) (by decide +kernel),
    brief (le_trans (by decide) (mem_Icc.1 hM).1) (mem_Icc.1 hB).1⟩, ⟨by decide, by decide, fun _ => ?_⟩, fun x y E c T M idle h => ?_,
    ⟨.pair (.num 0) (.num 0), .num 0, .pair (.num 0) (.num 0), .num 0⟩, by simp [Reduction.size, Code.size], fun _ _ => trivial⟩
  · have := (mem_Icc.1 hM).2; have := (mem_Icc.1 hB).2; show 3 + 64 + 1 + 1 + 1 + 32 + M + B < _; omega
  · simp [foe, Law.Calls, Call.isOra, Call.kind, Kem.Call.passes]
  · have w := h.2.2.1 (fun _ => List.replicate 1568 1) (List.length_replicate.trans_le (by decide)) Bool seen false
      (by rintro (_ | _) _ r m <;> cases (PMF.mem_support_pure_iff _ _).1 m <;> exact Nat.one_le_two_pow) {r | r.2 = true}
    rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun r hr => by exact must.seen r hr,
      (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun r hr e => by simp [unseen _ (idle _) r hr] at e), zero_add] at w
    exact one_pos.not_ge w
end MoulinMajority.Adaptive.OnBytes.Counted.Witness.KemIdle
