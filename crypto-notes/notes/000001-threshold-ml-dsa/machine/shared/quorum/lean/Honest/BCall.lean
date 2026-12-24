import Honest.BCut
import Honest.Stmt
/-! Calls of the specification answer with bytes and keep their party. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical

def Seeded (P : SP) : Prop := ∀ s ∈ P.seeds, IsBytes s
namespace Cf
theorem nil : IsBytes [] := fun _ h => nomatch h
theorem app {a b : Bytes} (ha : IsBytes a) (hb : IsBytes b) : IsBytes (a ++ b) := fun x hx => (List.mem_append.1 hx).elim (ha x) (hb x)
theorem flat {l : List Bytes} (h : ∀ s ∈ l, IsBytes s) : IsBytes l.flatten := fun x hx => by
  obtain ⟨s, hs, hx⟩ := List.mem_flatten.1 hx; exact h s hs x hx
theorem flatM {α : Type} {l : List α} {f : α → Bytes} (h : ∀ s ∈ l, IsBytes (f s)) : IsBytes (l.flatMap f) := fun x hx => by
  obtain ⟨s, hs, hx⟩ := List.mem_flatMap.1 hx; exact h s hs x hx
theorem big (b : Big) (n : Nat) : IsBytes (b.take n) := fun x hx => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  unfold Big.byte; split
  · exact Fin.isLt _
  · decide
theorem bytesY {n : Nat} (y : Fin n → Fin 256) : IsBytes (bytesOf y) := fun x hx => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact Fin.isLt _
theorem xor : ∀ {a b : Bytes}, IsBytes a → IsBytes b → IsBytes (List.zipWith (· ^^^ ·) a b)
  | [], _, _, _ => by simpa using nil
  | _ :: _, [], _, _ => by simpa using nil
  | x :: a, y :: b, ha, hb => fun z hz => by
    rw [List.zipWith_cons_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Nat.xor_lt_two_pow (n := 8) (ha x List.mem_cons_self) (hb y List.mem_cons_self)
    · exact xor (fun w hw => ha w (List.mem_cons_of_mem _ hw)) (fun w hw => hb w (List.mem_cons_of_mem _ hw)) z hz
theorem enc (m : Inner) : IsBytes (encM m) := fun x hx => codec.byte m x hx
theorem zeros (n : Nat) : IsBytes (List.replicate n 0) := fun x hx => by rw [List.eq_of_mem_replicate hx]; decide

/-- The answer is bytes, and seeds and party stay. -/
def Keeps (sd : List Bytes) (p : Party) (r : Res) : Prop := IsBytes (outOf r.1) ∧ r.2.1.seeds = sd ∧ r.2.1.p = p
variable {o : Ops} {U : Setup} {sd : List Bytes} {p : Party} {P : SP}
theorem k_still (h1 : P.seeds = sd) (h2 : P.p = p) : Keeps sd p (still P) := ⟨nil, h1, h2⟩
theorem k_refuse (h1 : P.seeds = sd) (h2 : P.p = p) (j : Option Place) : Keeps sd p (refuse P j) := by
  refine ⟨?_, h1, h2⟩
  cases j with
  | none => exact nil
  | some j =>
    show IsBytes (outOf (if P.hd.kind = .batch then .complaint j else .quiet))
    split
    · intro x hx; rw [List.mem_singleton.1 hx]; exact j.isLt
    · exact nil
theorem sealed_bytes (y : Y) (w : Wt) (G H : List Place) (m : Inner) {keys : List Bytes} (hk : ∀ s ∈ keys, IsBytes s) :
    IsBytes (outOf (sealed o P y w G H m keys)) :=
  app (app (flatM fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact big _ _)
    (flat fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact big _ _))
    (xor (app (app (zeros 64) (flat hk)) (enc m)) (big _ _))
theorem k_emit (h1 : P.seeds = sd) (h2 : P.p = p) (m : Inner) {keys : List Bytes} (hk : ∀ s ∈ keys, IsBytes s) (f : Option File) :
    Keeps sd p (emit o U P m keys f) := ⟨sealed_bytes _ _ _ _ _ hk, h1, h2⟩
theorem k_emit0 (h1 : P.seeds = sd) (h2 : P.p = p) (m : Inner) (f : Option File) : Keeps sd p (emit o U P m [] f) :=
  k_emit (keys := []) h1 h2 m (fun _ h => absurd h List.not_mem_nil) f
theorem on_ok {Q : Res → Prop} (hr : ∀ j, Q (refuse P j)) (v : Verdict) {k : (Place → E2E.Vec) → Res} (hk : ∀ e, Q (k e)) : Q (onOk P v k) := by
  cases v with
  | drop => exact hr none
  | complain j => exact hr (some j)
  | ok e => exact hk e
theorem on_echo {Q : Res → Prop} (hr : ∀ j, Q (refuse P j)) {th nm sent len x} {k : (Place → E2E.Vec) → Res} (hk : ∀ e, Q (k e)) :
    Q (echoIn o U P th nm sent len x k) := by
  unfold Spec.echoIn; split
  · exact hr none
  · exact on_ok hr _ hk
theorem on_spread {Q : Res → Prop} (hr : ∀ j, Q (refuse P j)) {th nm sent x} {k : (Place → E2E.Vec) → Res} (hk : ∀ e, Q (k e)) :
    Q (spreadIn o U P th nm sent x k) := by
  unfold Spec.spreadIn; split
  · exact hr none
  · exact on_ok hr _ hk
theorem on_receive {Q : Res → Prop} (hr : ∀ j, Q (refuse P j)) {x sum rc} {k : Common → Y → Res} (hk : ∀ c th, Q (k c th)) :
    Q (receive o U P x sum rc k) := by
  unfold Spec.receive
  exact iteInduction (motive := Q) (fun _ => hr none) fun _ => hk _ _
theorem k_write (h1 : P.seeds = sd) (h2 : P.p = p) (k : Key) (d : E2E.Vec) : Keeps sd p (write o U P k d) := by
  unfold Spec.write; exact k_emit0 (by exact h1) (by exact h2) _ _
theorem k_passed (h1 : P.seeds = sd) (h2 : P.p = p) (cs : List Common) (v : E2E.Vec) : Keeps sd p (passed o U P cs v) := by
  unfold Spec.passed; split
  · exact k_emit0 (by exact h1) (by exact h2) _ _
  · exact k_emit0 (by exact h1) (by exact h2) _ _
  · split
    · exact k_write (by exact h1) (by exact h2) _ _
    · exact k_still (by exact h1) (by exact h2)
theorem k_last (h1 : P.seeds = sd) (h2 : P.p = p) (x sum rc) : Keeps sd p (last o U P x sum rc) := by
  refine on_receive (k_refuse h1 h2) fun _ _ => on_echo (k_refuse h1 h2) fun _ => ?_
  split
  · exact ⟨bytesY _, h1, h2⟩
  · exact k_still (by exact h1) (by exact h2)
theorem k_keygen (h1 : P.seeds = sd) (h2 : P.p = p) (rid cs x sum rc) : Keeps sd p (keygen o U P rid cs x sum rc) := by
  have r := k_refuse h1 h2
  unfold Spec.keygen; simp only []; split
  · exact k_last h1 h2 _ _ _
  refine on_receive r fun c th => ?_
  split
  · split
    · exact r none
    · exact k_emit0 (by exact h1) (by exact h2) _ _
  split
  · exact on_echo r fun _ => k_emit0 (by exact h1) (by exact h2) _ _
  split
  · exact on_spread r fun _ => k_emit0 (by exact h1) (by exact h2) _ _
  refine on_echo r fun _ => ?_
  split
  · exact r none
  · exact k_write (by exact h1) (by exact h2) _ _
theorem k_batch (h1 : P.seeds = sd) (h2 : P.p = p) (cs x sum rc) : Keeps sd p (batch o U P cs x sum rc) := by
  have r := k_refuse h1 h2
  unfold Spec.batch; simp only []; split
  · exact k_still (by exact h1) (by exact h2)
  refine on_receive r fun c th => ?_
  split
  · exact on_spread r fun _ => k_emit0 (by exact h1) (by exact h2) _ _
  · exact on_echo r fun _ => k_still (by exact h1) (by exact h2)
theorem k_run (hs : Seeded P) (rid x sum rc) : Keeps P.seeds P.p (run o U P rid x sum rc) := by
  have r := k_refuse (P := P) rfl rfl
  unfold Spec.run; simp only []; split
  · exact k_still (by rfl) (by rfl)
  refine on_receive r fun c th => ?_
  split
  · exact r none
  split
  · refine k_emit (by rfl) (by rfl) _ (fun s h => ?_) _
    split at h
    · cases h
    · obtain ⟨n, -, rfl⟩ := List.mem_map.1 h
      rw [List.getD_eq_getElem?_getD]
      cases e : P.seeds[n]? with
      | none => exact nil
      | some y => exact hs y (List.mem_of_getElem? e)
  · exact k_passed (by rfl) (by rfl) _ _
  · next j _ => exact ⟨fun x hx => by rw [List.mem_singleton.1 hx]; exact j.isLt, rfl, rfl⟩
  · exact k_still (by rfl) (by rfl)
theorem k_reply (hs : Seeded P) (x sum rc) : Keeps P.seeds P.p (reply o U P x sum rc) := by
  unfold Spec.reply; split
  · exact k_run hs _ _ _ _
  · split
    · exact k_keygen rfl rfl _ _ _ _ _
    · exact k_batch rfl rfl _ _ _ _
    · exact k_last rfl rfl _ _ _
  · exact k_still (by rfl) (by rfl)

theorem k_begin (cs k own ms I M) : Keeps P.seeds P.p (begin o U P cs k own ms I M) := by
  unfold Spec.begin; split
  · exact k_still rfl rfl
  · exact ⟨app (app (flatM fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact big _ _) nil)
      (xor (app (app (zeros 64) nil) (enc _)) (big _ _)), rfl, rfl⟩
/-- Seeds and party stay. -/
def Same (P : SP) (r : Res) : Prop := r.2.1.seeds = P.seeds ∧ r.2.1.p = P.p
theorem s_online (cs k t φ x sum lk) : Same P (online o U P cs k t φ x sum lk) := by
  unfold Spec.online
  refine iteInduction (motive := Same P) (fun _ => iteInduction (motive := Same P) (fun _ => ⟨rfl, rfl⟩) fun _ => ?_) fun _ =>
    iteInduction (motive := Same P) (fun _ => iteInduction (motive := Same P) (fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩
  split <;> exact ⟨rfl, rfl⟩
theorem s_free (t φ g b x) : Same P (free o P t φ g b x) := by
  unfold Spec.free
  exact iteInduction (motive := Same P) (fun _ => ⟨rfl, rfl⟩) fun _ => iteInduction (motive := Same P) (fun _ => ⟨rfl, rfl⟩) fun _ =>
    iteInduction (motive := Same P) (fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩
theorem s_opening (φ tags) : Same P (opening o U P φ tags) ∧ IsBytes ((outOf (opening o U P φ tags).1).drop 16) := by
  unfold Spec.opening
  refine iteInduction (motive := fun r : Res => Same P r ∧ IsBytes ((outOf r.1).drop 16)) (fun _ => ⟨⟨rfl, rfl⟩, nil⟩) fun _ => ⟨⟨rfl, rfl⟩, ?_⟩
  have l : ∀ L, (maskOf L).length = 16 := fun L => by simp [maskOf, tab]
  show IsBytes ((maskOf _ ++ List.flatten _).drop 16)
  rw [List.drop_left' (l _)]
  refine flat fun s hs => ?_
  split at hs
  · rw [List.mem_singleton.1 hs]
    exact (octs_sumOf fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact octs_take _ _).2
  · cases hs
theorem s_steps (rid cs k φ t r b) : Same P (steps o U P rid cs k φ t r b) ∧ (r = 0 → IsBytes ((outOf (steps o U P rid cs k φ t r b).1).drop 16)) := by
  unfold Spec.steps
  by_cases c : r = 0
  · simp only [if_pos c]
    split
    · exact ⟨(s_opening _ _).1, fun _ => (s_opening _ _).2⟩
    · exact ⟨⟨rfl, rfl⟩, fun _ => nil⟩
  refine ⟨?_, fun z => absurd z c⟩
  simp only [if_neg c]
  refine iteInduction (motive := Same P) (fun _ => ?_) fun _ => iteInduction (motive := Same P) (fun _ => ⟨rfl, rfl⟩) fun _ => ?_
  · split
    · unfold Spec.check; exact iteInduction (motive := Same P) (fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · split
    · exact s_online ..
    · exact ⟨rfl, rfl⟩
theorem f_first (hs : Seeded P) (ns cts rc) : let r := first o U P ns cts rc; IsBytes (outOf r.1) ∧ Seeded r.2.1 ∧ r.2.1.p = P.p := by
  unfold Spec.first; simp only []; split
  · exact ⟨nil, hs, rfl⟩
  split
  · next m e =>
    refine ⟨app (enc _) (flat fun s h => ?_), fun s h => ?_, rfl⟩
    · rcases List.mem_append.1 h with h | h <;> obtain ⟨y, -, rfl⟩ := List.mem_map.1 h <;> exact big _ _
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 h; exact big _ _
  · exact ⟨nil, hs, rfl⟩
theorem Keeps.facts {r : Res} (hs : Seeded P) (h : Keeps P.seeds P.p r) : IsBytes (outOf r.1) ∧ Seeded r.2.1 ∧ r.2.1.p = P.p :=
  ⟨h.1, fun s x => hs s (h.2.1 ▸ x), h.2.2⟩
end Cf

theorem call_facts (o : Ops) (U : Setup) {P : SP} (h : Seeded P) {e : Entry} (he : e ∈ [Entry.first, .step, .begin, .assist]) (inp msg : Bytes) :
    let r := call o U P e inp msg; IsBytes (outOf r.1) ∧ Seeded r.2.1 ∧ r.2.1.p = P.p := by
  have s := (Cf.k_still (P := P) rfl rfl).facts h
  rw [List.mem_cons, List.mem_cons] at he
  rcases he with rfl | rfl | he
  · unfold Spec.call; simp only []; split
    · exact s
    split
    · exact s
    split
    · exact (Cf.k_refuse rfl rfl none).facts h
    · exact Cf.f_first h _ _ _
  · unfold Spec.call; simp only []; split
    · exact s
    split
    · exact (Cf.k_reply h _ _ _).facts h
    · exact s
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> unfold Spec.call <;> simp only [] <;> split
    all_goals first | exact s | skip
    all_goals split
    all_goals first | exact s | skip
    all_goals split
    all_goals first | exact s | exact (Cf.k_begin ..).facts h
theorem phase_facts (o : Ops) (U : Setup) (P : SP) (inp msg : Bytes) : Cf.Same P (call o U P .free inp msg) ∧ Cf.Same P (call o U P .phase inp msg) ∧
    (inp.getD 1 255 = 0 → IsBytes ((outOf (call o U P .phase inp msg).1).drop 16)) := by
  refine ⟨?_, ?_⟩
  · unfold Spec.call; simp only []; split
    · exact ⟨rfl, rfl⟩
    split
    · split
      · exact Cf.s_free ..
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · unfold Spec.call; simp only []; split
    · exact ⟨⟨rfl, rfl⟩, fun _ => Cf.nil⟩
    split
    · exact Cf.s_steps ..
    · exact ⟨⟨rfl, rfl⟩, fun _ => Cf.nil⟩
/-- What the coordinator reads as bytes in an answer. -/
def Byt (e : Entry) (inp out : Bytes) : Prop :=
  (e ∈ [Entry.first, .step, .begin, .assist] → IsBytes out) ∧ (e = .phase → inp.getD 1 255 = 0 → IsBytes (out.drop 16))
theorem call_all (o : Ops) (U : Setup) {P : SP} (h : Seeded P) {e : Entry} (he : e ∈ [Entry.phase, .free, .first, .step, .begin, .assist])
    (inp msg : Bytes) : let r := call o U P e inp msg; Byt e inp (outOf r.1) ∧ Seeded r.2.1 ∧ r.2.1.p = P.p := by
  have F := phase_facts o U P inp msg
  rw [List.mem_cons, List.mem_cons] at he
  rcases he with rfl | rfl | he
  · exact ⟨⟨fun c => absurd c (by decide), fun _ => F.2.2⟩, fun s x => h s (F.2.1.1 ▸ x), F.2.1.2⟩
  · exact ⟨⟨fun c => absurd c (by decide), fun c => nomatch c⟩, fun s x => h s (F.1.1 ▸ x), F.1.2⟩
  · have G := call_facts o U h he inp msg
    exact ⟨⟨fun _ => G.1, fun c => by subst c; exact absurd he (by decide)⟩, G.2⟩
attribute [local irreducible] Kem.encaps in
theorem start_facts (o : Ops) (U : Setup) (C : Crew) (i : Place) :
    IsBytes (outOf (C.start o U i).1) ∧ Seeded (C.start o U i).2 ∧ (C.start o U i).2.p = partyAt C.hd i := by
  refine ⟨Cf.app (Cf.bytesY _) (Cf.flatM fun x hx => ?_), fun _ h => (nomatch h), rfl⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
  exact Kem.cipher_bytes _ _
end Threshold.Moulin.Hon
