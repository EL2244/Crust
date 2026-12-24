import GyreHelped.Links.Witness.Relay.Steps
import GyreHelped.Links.Witness.Signs.LinkUp
/-! # The relay links all parties

Each party shows its fresh key and sends its ciphertexts, and then takes those of its peers. After that each party's step 3 passes on the
ciphertexts and MACs that its peers sent, and gives it the keys of the table (`link_up`, `third_runs`). -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ} {C : Choice p L κ S} {σ : Fin S} {r : Run p}
  {cap : ℕ} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {keys : Party p → κ.EK}

theorem member_role {a : Party p} (h : a ∈ members p) : party (role a) = a := by
  obtain ⟨x, -, rfl⟩ := mem_image.1 h
  cases x with
  | inl a => rw [role_party_inl]
  | inr i => rw [role_party_inr, party_keyDealer]
theorem peer_mem {a : Party p} {b : Role p} (h : party b ≠ a) : party b ∈ (net p L).members.erase a := mem_erase.2 ⟨h, party_mem b⟩
theorem put_other {B : (net p L).Ends κ} {r} {a b : Party p} {e} (h : b ≠ a) : B.put r a e r b = B r b := by
  simp only [Net.Ends.put, update_self]; exact update_of_ne h ..
theorem tied_put {B : Wires p L κ} {a x l k z} (h : C.Tied σ r B a)
    (e : ∀ b : Role p, l (party b) = C.key σ r true (party x) (party b) ∧ k (party b) = C.key σ r false (party x) (party b)) :
    C.Tied σ r (B.1.put r (party x) (.linked l k), z) a := by
  obtain ⟨l', k', e', h⟩ := h
  by_cases q : party a = party x
  · exact ⟨l, k, by rw [q]; exact put_self, by rw [q]; exact e⟩
  · exact ⟨l', k', (put_other q).trans e', h⟩

theorem step_links (C : Choice p L κ S) (u : Both p L κ) : (∀ x k, exec (step C cap H E sl) (play (.first x r k)) u =
    ((exec (op C) (links (.first r (party x) k)) u.2).1, u.1, (exec (op C) (links (.first r (party x) k)) u.2).2)) ∧
    ∀ x k c, exec (step C cap H E sl) (play (.second x r k c)) u =
    ((exec (op C) (links (.second r (party x) k c)) u.2).1, u.1, (exec (op C) (links (.second r (party x) k c)) u.2).2) := by
  constructor <;> intros <;> rw [run_play] <;> simp only [step, answerWith] <;> erw [exec_map] <;> rfl

section Steps
variable (C σ r)
/-- Party `a` has taken step 1 and replied `o`. -/
def AtFirst (o : Option (κ.EK × (Party p → Option κ.CT))) (B : Wires p L κ) (a : Party p) : Prop :=
  (∃ v, o = some (C.pub (some σ, a), v) ∧ ∀ b, party b ≠ a → v (party b) = some (carried C.z σ false (party b) a)) ∧
  ∃ sent, B.1 r a = .first sent ∧ ∀ b, party b ≠ a → ∀ x ∈ (net p L).link σ false a (party b), sent (party b) = some (C.z.links x)
/-- Party `a` has taken step 2 and replied `o`. -/
def AtSecond (o : Option (Party p → Option (κ.CT × Key))) (B : Wires p L κ) (a : Party p) : Prop := ∃ k n f t,
  B.1 r a = .second k n f t ∧ k a = (C.own r a).1 ∧ ∀ b, party b ≠ a →
    k (party b) = C.pairKey σ r false a (party b) ∧ f (party b) = C.pub (some σ, party b) ∧
    t (party b) = (((net p L).link σ true a (party b)).elim 0 fun x => (C.z.links x).2) ∧
    o.bind (· (party b)) = some (carried C.z σ true (party b) a, C.raw (.link (C.pairKey σ r false a (party b)) r
      a (party b) (C.pub (some σ, a)) (C.pub (some σ, party b)) (carried C.z σ true (party b) a)))
end Steps

variable (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hS : 0 < S)
include hp hC in
/-- **All parties take steps 1 and 2.** -/
theorem link_up : let y := exec (step C cap H E sl) (linkUp₂ r keys) (.empty, .start)
    y.2.1 = .empty ∧ y.2.2.2 = [r] ∧ ∀ a, AtSecond C ⟨0, hS⟩ r (y.1 (party a)) y.2.2 (party a) := by
  have lk (f) {a : Party p} (ha : a ∈ members p) {b : Role p} (hb : party b ≠ a) : ∃ x, (net p L).link ⟨0, hS⟩ f a (party b) = some x := by
    obtain ⟨x, hx, -⟩ := link_some (L := L) hp hC ⟨0, hS⟩ f (a := role a) (b := b) (by rw [member_role ha]; exact hb.symm)
    exact ⟨x, member_role ha ▸ hx⟩
  obtain ⟨⟨a1, -, -⟩, a2⟩ := exec_loop (h := step C cap H E sl)
    (f := fun a => if a ∈ members p then play (.first (role a) r keys) else pure none)
    (fun m u => u.1 = .empty ∧ (u.2.2 = [] ∨ u.2.2 = [r]) ∧ ∀ a : Party p, m ≤ a.val → u.2.1 r a = .idle)
    (fun a o u => a ∈ members p → u.2.2 = [r] ∧ AtFirst C ⟨0, hS⟩ r o u.2 a) (fun a ⟨s, B, l⟩ ⟨h1, h2, h3⟩ => by
      split
      swap; · exact ⟨⟨h1, h2, fun b hb => h3 b (by omega)⟩, fun h => (‹¬ _› h).elim, fun _ _ _ h => h⟩
      next ha =>
      have en : (net p L).enter l r = [r] := enter_first _ h2
      obtain ⟨sent, e, hs⟩ := real_first C.below C.pub C.own (σ := ⟨0, hS⟩) keys (h3 a le_rfl) (en ▸ slot_first (net p L) hS r)
        (member_role ha ▸ (party_honest hp (role a)).2 (good hC _))
      have : exec (step C cap H E sl) (play (.first (role a) r keys)) (s, B, l) =
          (some (C.pub (some ⟨0, hS⟩, a), fun b => (sent b).map (·.1)), s, B.put r a (.first sent), [r]) := by
        rw [(step_links ..).1, member_role ha, op_links]; erw [e, en]; rfl
      rw [this]
      refine ⟨⟨h1, .inr rfl, fun b hb => (put_other (by rintro rfl; omega)).trans (h3 b (by omega))⟩,
        fun _ => ⟨rfl, ⟨_, rfl, fun c hc => ?_⟩, sent, put_self, fun c hc x hx => hs _ (peer_mem hc) x hx⟩,
        fun b hb o h hm => ⟨rfl, (h hm).2.1, ((h hm).2.2).imp fun _ q => ⟨(put_other hb.ne).trans q.1, q.2⟩⟩⟩
      obtain ⟨x, hx⟩ := lk false ha hc
      exact (congrArg (Option.map Prod.fst) (hs _ (peer_mem hc) x hx)).trans
        (show some (C.z.links x).1 = some (carried C.z ⟨0, hS⟩ false (party c) a) by rw [carried, hx]; rfl))
    (s := (.empty, .start)) ⟨rfl, .inl rfl, fun _ _ => rfl⟩
  simp only [linkUp₂, forEach, exec_bind]
  generalize exec (step C cap H E sl) (each _ fun a => if a ∈ members p then play (.first (role a) r keys) else pure none) _ = y at a1 a2
  obtain ⟨one, u⟩ := y
  have st : u.2.2 = [r] := (a2 _ (party_mem (L := L) (.inl ⟨0, by have := hp.1.2.2.1; omega⟩))).1
  obtain ⟨⟨b1, b2, -⟩, b3⟩ := exec_loop (h := step C cap H E sl)
    (f := fun a => if a ∈ members p then play (.second (role a) r (fun b => ((one b).map (·.1)).getD (keys b))
      fun b => ((one b).bind (·.2 a)).getD (κ.encaps (keys b)).support_nonempty.some.1) else pure none)
    (fun m u => u.1 = .empty ∧ u.2.2 = [r] ∧ ∀ a ∈ members p, m ≤ a.val → AtFirst C ⟨0, hS⟩ r (one a) u.2 a)
    (fun a o u => a ∈ members p → AtSecond C ⟨0, hS⟩ r o u.2 a) (fun a ⟨s, B, l⟩ ⟨h1, h2, h3⟩ => by
      split
      swap; · exact ⟨⟨h1, h2, fun b hb hm => h3 b hb (by omega)⟩, fun h => (‹¬ _› h).elim, fun _ _ _ h => h⟩
      next ha =>
      obtain rfl : l = [r] := h2
      obtain ⟨sent, hB, hs⟩ := (h3 a ha le_rfl).2
      obtain ⟨v, k, n, t, e, hk, ht⟩ := real_second C.below C.pub C.own (σ := ⟨0, hS⟩) (l := [r])
        (fun b => ((one b).map (·.1)).getD (keys b)) (fun b => ((one b).bind (·.2 a)).getD (κ.encaps (keys b)).support_nonempty.some.1) hB
        (slot_first (net p L) hS r)
      have : exec (step C cap H E sl) (play (.second (role a) r (fun b => ((one b).map (·.1)).getD (keys b))
          fun b => ((one b).bind (·.2 a)).getD (κ.encaps (keys b)).support_nonempty.some.1)) (s, B, [r]) =
          (some v, s, B.put r a (.second k n (fun b => ((one b).map (·.1)).getD (keys b)) t), [r]) := by
        rw [(step_links ..).2, member_role ha, op_links]; erw [e]; rfl
      rw [this]
      refine ⟨⟨h1, rfl, fun b hb hm => ⟨(h3 b hb (by omega)).1, (h3 b hb (by omega)).2.imp fun _ q =>
          ⟨(put_other (by rintro rfl; omega)).trans q.1, q.2⟩⟩⟩, fun _ => ⟨k, n, _, t, put_self, hk, fun c hc => ?_⟩,
        fun b hb o h hm => let ⟨k', n', f', t', q⟩ := h hm; ⟨k', n', f', t', (put_other hb.ne).trans q.1, q.2⟩⟩
      obtain ⟨w, w1, w2⟩ := (a2 _ (party_mem (L := L) c)).2.1
      obtain ⟨x, hx⟩ := lk false ha hc
      obtain ⟨y, hy⟩ := lk true ha hc
      replace w1 : one (party c) = _ := w1
      replace w2 := w2 (role a) (by rw [member_role ha]; exact hc.symm)
      rw [member_role ha] at w2
      have f1 : ((one (party c)).map (·.1)).getD (keys (party c)) = C.pub (some ⟨0, hS⟩, party c) := by rw [w1]; rfl
      obtain ⟨t1, t2, t3⟩ := ht _ (peer_mem hc) f1 y hy
      have k1 : k (party c) = C.pairKey ⟨0, hS⟩ r false a (party c) := by
        rw [t1, hs c hc x hx, Choice.pairKey, hx]
        simp only [w1, Option.bind_some, w2, Option.getD_some]
        rfl
      refine ⟨k1, f1, by rw [t2, hy]; rfl, t3.trans ?_⟩
      rw [← t1, k1, carried, hy]
      erw [f1]
      rfl) (s := u) ⟨a1, st, fun a ha _ => (a2 a ha).2⟩
  exact ⟨b1, b2, fun a => b3 _ (party_mem (L := L) a)⟩

/-- **Step 3 passes** on what the peers sent, and the party's process of key generation begins. -/
theorem third_runs (hm : C.Meets ⟨0, hS⟩ r) {two : Second p κ} {B₀ : Wires p L κ}
    (h₀ : ∀ a, AtSecond C ⟨0, hS⟩ r (two (party a)) B₀ (party a)) {x : Role p} {s : State p L} {B : (net p L).Ends κ}
    (hB : B r (party x) = B₀.1 r (party x)) (hA : p.settingA = true → x.isLeft) (hc : s.keys.length < cap) : ∃ l k,
    exec (step C cap H E sl) (third r keys two x) (s, B, [r]) = (some s.keys.length, { s with
      keys := s.keys ++ [⟨.start x r 0 (fun _ => 0, 0), 0, 0, 0, none, none, C.digest (.name r), []⟩] }, B.put r (party x) (.linked l k), [r]) ∧
    ∀ b : Role p, l (party b) = C.key ⟨0, hS⟩ r true (party x) (party b) ∧ k (party b) = C.key ⟨0, hS⟩ r false (party x) (party b) := by
  obtain ⟨k, n, f, t, e, hk, ht⟩ := h₀ x
  have got {c : Role p} (hc : party c ≠ party x) := let ⟨_, _, _, _, _, _, h⟩ := h₀ c; (h x hc.symm).2.2.2
  obtain ⟨k', e', hk', ht'⟩ := real_third C.below C.pub C.own (σ := ⟨0, hS⟩) (l := [r])
    (fun b => (((two b).bind (· (party x))).getD ((κ.encaps (keys b)).support_nonempty.some.1, 0)).1)
    (fun b => (((two b).bind (· (party x))).getD ((κ.encaps (keys b)).support_nonempty.some.1, 0)).2) (hB.trans e)
    (slot_first (net p L) hS r) fun b hb => by
      obtain ⟨c, -, rfl⟩ := mem_image.1 (mem_erase.1 hb).2
      have hc := (mem_erase.1 hb).1
      simp only [got hc, Option.getD_some]
      rw [(ht c hc).1, (ht c hc).2.1, hm false x c hc.symm]
      erw [got hc]
      rfl
  refine ⟨k, k', ?_, fun b => ?_⟩
  · rw [third, run_play]
    simp only [step, answerWith, if_pos (And.intro hA hc)]
    erw [exec_bind, op_links, e']
    rfl
  unfold Choice.key
  by_cases q : party b = party x
  · simp only [q, if_true, hk, Bool.false_eq_true, if_false]
    exact ⟨trivial, hk'⟩
  · simp only [if_neg q, (ht b q).1, Bool.not_true, Bool.not_false, true_and]
    rw [ht' _ (peer_mem q), (ht b q).2.2.1]
    simp only [got q]
    rfl
end GyreHelped.Links.Witness
