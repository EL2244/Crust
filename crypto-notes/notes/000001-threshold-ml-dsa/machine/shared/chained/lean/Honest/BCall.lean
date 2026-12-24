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
theorem evalH_map {α β : Type} [Inhabited α] [Inhabited β] (H : Bytes → Y) (f : α → β) {Q : β → Prop} (hf : ∀ a, Q (f a)) (h0 : Q default) :
    ∀ T : Skel.Prog Bytes Y α, Q (evalH H (T.map f))
  | .ret a => hf a
  | .ask x k => evalH_map H f hf h0 (k (H x))
  | .coin .. => h0
theorem encResp (H : Bytes → Y) (x : List FP) (z : List Fq) : IsBytes (evalH H (encRespProg x z)) :=
  evalH_map H _ (fun ys => xor (app (zeros 32) (flatM fun y _ w hw => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hw; exact Nat.mod_lt _ (by decide))) (flatM fun y _ => bytesY y)) nil _
theorem send_encResps (R : Par) (v : View) (key : E2E.Vec) (i : Place) (tr : List Reply) : (R.send v key i tr).encResps = [] := by
  unfold Par.send
  split
  · unfold Par.sendR; simp only []; repeat' split
    all_goals rfl
  · split
    · unfold Par.sendP; simp only []; repeat' split
      all_goals rfl
    · unfold Par.sendKB; simp only []; repeat' split
      all_goals rfl
theorem join_encResps (R : Par) (ω : Om) (t : RunSt) (i : Place) (J : Join) {m : Msg} (h : (R.step ω t (.join i J)).1 = .msg m) : m.encResps = [] := by
  simp only [Par.step] at h
  split at h
  · simp only [Par.emit] at h
    split at h
    · cases h
    · cases h; exact send_encResps ..
  · cases h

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
    (xor (app (app (zeros 48) (flat hk)) (enc m)) (big _ _))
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

/-- As Keeps, and no stored share. -/
def Plain (P : SP) (r : Res) : Prop := Keeps P.seeds P.p r ∧ r.2.2 = none
theorem p_refuse (j : Option Place) : Plain P (refuse P j) := ⟨k_refuse rfl rfl j, rfl⟩
theorem p_still {P' : SP} (h1 : P'.seeds = P.seeds) (h2 : P'.p = P.p) : Plain P (still P') := ⟨k_still (by exact h1) (by exact h2), rfl⟩
theorem p_begin (cs k I M) : Plain P (begin o U P cs k I M) := by
  unfold Spec.begin; split
  · exact p_still (by rfl) (by rfl)
  · exact ⟨⟨sealed_bytes _ _ _ _ _ (fun _ h => nomatch h), rfl, rfl⟩, rfl⟩
theorem p_online (cs k t φ x sum) : Plain P (online o U P cs k t φ x sum) := by
  unfold Spec.online; simp only []; split
  · split
    · exact p_refuse none
    refine on_echo p_refuse fun _ => ?_
    split
    · exact p_still (by rfl) (by rfl)
    · exact ⟨⟨app (app (enc _) nil) nil, rfl, rfl⟩, rfl⟩
  · exact on_echo p_refuse fun _ => ⟨⟨app (app (enc _) (flat fun s h => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 h; exact encResp _ _ _)) nil, rfl, rfl⟩, rfl⟩
theorem p_free (t φ j x) : Plain P (free P t φ j x) := by
  unfold Spec.free; simp only []; split
  · exact p_still (by rfl) (by rfl)
  split
  · exact p_still (by rfl) (by rfl)
  split
  · exact ⟨⟨app (app (enc _) nil) nil, rfl, rfl⟩, rfl⟩
  · exact p_refuse none
theorem p_call {e : Entry} (he : e ∈ [Entry.begin, .phase, .free]) (inp msg : Bytes) : Plain P (call o U P e inp msg) := by
  have s : Plain P (still P) := p_still (by rfl) (by rfl)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  unfold Spec.call; simp only []; split
  · exact s
  rcases he with rfl | rfl | rfl <;> simp only [] <;> split
  · split
    · exact p_begin _ _ _ _
    · exact s
  · exact s
  · split
    · exact s
    · split
      · exact p_online _ _ _ _ _ _
      · exact s
  · exact s
  · split
    · exact s
    · exact p_free _ _ _ _
  · exact s
theorem f_first (hs : Seeded P) (ns cts rc) : let r := first o U P ns cts rc; IsBytes (outOf r.1) ∧ Seeded r.2.1 ∧ r.2.1.p = P.p := by
  unfold Spec.first; simp only []; split
  · exact ⟨nil, hs, rfl⟩
  split
  · next m e =>
    refine ⟨app (app (enc _) ?_) (flat fun s h => ?_), fun s h => ?_, rfl⟩
    · rw [join_encResps _ _ _ _ _ e]; exact nil
    · rcases List.mem_append.1 h with h | h <;> obtain ⟨y, -, rfl⟩ := List.mem_map.1 h <;> exact big _ _
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 h; exact big _ _
  · exact ⟨nil, hs, rfl⟩
theorem Keeps.facts {r : Res} (hs : Seeded P) (h : Keeps P.seeds P.p r) : IsBytes (outOf r.1) ∧ Seeded r.2.1 ∧ r.2.1.p = P.p :=
  ⟨h.1, fun s x => hs s (h.2.1 ▸ x), h.2.2⟩
end Cf

theorem call_facts (o : Ops) (U : Setup) {P : SP} (h : Seeded P) {e : Entry} (he : e ∈ [Entry.first, .step, .begin, .phase, .free]) (inp msg : Bytes) :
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
  · exact (Cf.p_call he inp msg).1.facts h
attribute [local irreducible] Kem.encaps in
theorem start_facts (o : Ops) (U : Setup) (C : Crew) (i : Place) :
    IsBytes (outOf (C.start o U i).1) ∧ Seeded (C.start o U i).2 ∧ (C.start o U i).2.p = partyAt C.hd i := by
  refine ⟨Cf.app (Cf.bytesY _) (Cf.flatM fun x hx => ?_), fun _ h => (nomatch h), rfl⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
  exact Kem.cipher_bytes _ _
end Threshold.Moulin.Hon
