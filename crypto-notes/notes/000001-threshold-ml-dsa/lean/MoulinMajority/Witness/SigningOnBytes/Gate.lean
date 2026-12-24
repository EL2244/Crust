import MoulinMajority.Witness.Approvals.PassMore
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.ByteMove.Run.Gate
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte MoulinMajority.Approvals
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β τ : Type} (o : Oracles) (h : Bytes → Dig) (M : (x : ByteMove G) → τ → x.Reply → τ → Prop)

def Mk : (x : ByteMove G) → τ → x.Reply → τ → Prop
  | .fn (.hash a), z, y, z' => y = h a ∧ z' = z
  | .ora a, z, y, z' => y = o a ∧ z' = z
  | x, z, y, z' => M x z y z'
def Wq (p : D G β) (d : Hosts G) (z : τ) (P : Option β → Hosts G → τ → Prop) : Prop := ∀ r d' z', Approvals.Path (Mk o h M) (p d) z (r, d') z' → P r d' z'
variable {o h M} {k : Kit G} {d : Hosts G} {z : τ} {P : Option β → Hosts G → τ → Prop}
theorem wq_ret {r : Option β} {d' : Hosts G} {p : D G β} (e : p d = .ret (r, d')) : Wq o h M p d z P ↔ P r d' z :=
  ⟨fun u => u r d' z (e ▸ ⟨rfl, rfl⟩), fun u r₁ d₁ z₁ v => by rw [e] at v; obtain ⟨e₁, rfl⟩ := v; cases e₁; exact u⟩
theorem wq_pure (a : β) : Wq o h M (pure a) d z P ↔ P (some a) d z := wq_ret rfl
theorem wq_failure : Wq o h M failure d z P ↔ P none d z := wq_ret rfl
theorem wq_get {P} : Wq o h M get d z P ↔ P (some d) d z := wq_ret rfl
theorem wq_set {P} (d' : Hosts G) : Wq o h M (set d') d z P ↔ P (some ⟨⟩) d' z := wq_ret rfl
theorem wq_modify {P} (f : Hosts G → Hosts G) : Wq o h M (modify f) d z P ↔ P (some ⟨⟩) (f d) z := wq_ret rfl
theorem wq_need {P} (c : Prop) : Wq o h M (Approvals.need c) d z P ↔ (c → P (some ()) d z) ∧ (¬ c → P none d z) := by
  unfold Approvals.need; split_ifs with u <;> simp [wq_pure, wq_failure, u]
theorem wq_bind (p : D G α) (f : α → D G β) : Wq o h M (p >>= f) d z P ↔
    Wq o h M p d z fun r d₁ z₁ => match r with | some a => Wq o h M (f a) d₁ z₁ P | none => P none d₁ z₁ := by
  have e : (p >>= f) d = p d >>= fun r => match r.1 with | some a => f a r.2 | none => .ret (none, r.2) := by
    show (p d >>= fun r => _) = _
    congr 1; funext ⟨r, s⟩; cases r <;> rfl
  unfold Wq; rw [e]; simp only [path_bind]
  constructor
  · intro u r d₁ z₁ v; cases r
    · exact u _ _ _ ⟨_, _, v, rfl, rfl⟩
    · exact fun r' d' z' w => u _ _ _ ⟨_, _, v, w⟩
  · rintro u r d' z' ⟨⟨r₁, d₁⟩, z₁, v, w⟩; have := u _ _ _ v; cases r₁
    · obtain ⟨e₁, rfl⟩ := w; cases e₁; exact this
    · exact this _ _ _ w
theorem wq_map (f : α → β) (p : D G α) : Wq o h M (f <$> p) d z P ↔ Wq o h M p d z fun r => P (r.map f) := by
  rw [← bind_pure_comp, wq_bind]
  exact forall₃_congr fun r _ _ => imp_congr_right fun _ => by cases r <;> simp [wq_pure]
theorem wq_pass (x : ByteMove G) (f : x.Reply → Option β) : Wq o h M (Approvals.pass x f) d z P ↔ ∀ y z', Mk o h M x z y z' → P (f y) d z' :=
  ⟨fun u y z' v => u _ _ _ ⟨y, z', v, rfl, rfl⟩, fun u r d' z' ⟨y, z₁, v, e, e'⟩ => by cases e; cases e'; exact u _ _ v⟩
theorem mk_ora {x y z'} : Mk o h M (.ora x) z y z' ↔ y = o x ∧ z' = z := Iff.rfl
theorem mk_hash {x y z'} : Mk o h M (.fn (.hash x)) z y z' ↔ y = h x ∧ z' = z := Iff.rfl
theorem wq_ora (x : Ora) {P : Option x.Ans → Hosts G → τ → Prop} : Wq o h M (Approvals.ora x) d z P ↔ P (some (o x)) d z := by
  rw [Approvals.ora, wq_pass]; simp only [mk_ora]
  exact ⟨fun u => u _ _ ⟨rfl, rfl⟩, fun u _ _ ⟨a, b⟩ => by subst a b; exact u⟩
theorem wq_a (x) {P : Option Mat → Hosts G → τ → Prop} : Wq (β := Mat) o h M (Approvals.ora (.a x)) d z P ↔ P (some (o (.a x))) d z := wq_ora _
theorem wq_h (x) {P : Option Out → Hosts G → τ → Prop} : Wq (β := Out) o h M (Approvals.ora (.h x)) d z P ↔ P (some (o (.h x))) d z := wq_ora _
theorem wq_hashed {P} (w : String) (parts : List Bytes) :
    Wq o h M (hashed w parts) d z P ↔ P (some (hashOf h w parts)) (d.saw [encode (label w :: parts)]) z :=
  ⟨fun u => u _ _ _ ⟨_, _, mk_hash.2 ⟨rfl, rfl⟩, rfl, rfl⟩, fun u r d' z' ⟨y, z₁, v, e, e'⟩ => by
    obtain ⟨rfl, rfl⟩ := mk_hash.1 v; cases e; cases e'; exact u⟩
theorem wq_ite {c : Prop} [Decidable c] (p q : D G β) : Wq o h M (if c then p else q) d z P ↔
    (c → Wq o h M p d z P) ∧ (¬ c → Wq o h M q d z P) := by split_ifs with u <;> simp [u]
theorem wq_keyHash {P} (r : Report) : Wq o h M r.keyHash d z P ↔ P (some (Approvals.keyOf o h r.rho r.t)) (d.saw [keyIn o h r, imageIn o r]) z := by
  simp only [Report.keyHash, wq_bind, wq_a, wq_hashed]; rfl
theorem wq_holding {P} (r : Report) : Wq o h M (holding r) d z P ↔ P (some (holdsOf h r)) (d.saw [holdsIn r]) z := by
  simp only [holding, wq_map, wq_hashed]; rfl
theorem wq_certified {P} (f : File) : Wq o h M (certified f) d z P ↔ P (some (decide (Takes' o h f))) (d.saw [holdsIn f.1]) z := by
  simp only [certified, verify, recompute, digest, wq_bind, wq_holding, wq_a, wq_h, wq_pure]
  exact iff_of_eq (congrArg (fun b => P (some b) _ z) (decide_eq_decide.2 Iff.rfl))
theorem own_iff {hh r e} {P : Option (Party G × Report) → Hosts G → τ → Prop} (u : d.read k hh r.committee = some e) (a : e.2 = r) (b : r.Reads) :
    Wq o h M (ownRecord k hh r) d z P ↔ P (some e) (d.saw [keyIn o h r, imageIn o r, keyIn o h r, imageIn o r]) z := by
  simp only [ownRecord, wq_bind, wq_get, u, wq_keyHash, wq_need, wq_pure, saw_saw, a, b, true_and, true_implies, not_true,
    false_implies, and_true]; rfl
theorem respond_iff {c : ℕ} {t : Trace G} {common private'} {P} (e : d.traces[c]? = some t) (lv : t.live)
    (free : t.stores → d.read k (k.host t.party) t.new = none) : Wq o h M (Approvals.act k (.reply c common private')) d z P ↔
      ∀ y z', Mk o h M (.reply c common private') z y z' → P y (Wit.Pass.Held.replied o h d c t common private' (t.stores ∧ ∃ b ∈ y, 1 < b.length)) z' := by
  have fin : Wq o h M (do
      let y ← Approvals.pass (.reply c common private') id
      if t.stores ∧ 1 < y.length then
        let t' := t.next h common private'
        let _ ← t'.r.keyHash
        modify fun s => { s with disk := (t.party, ⟨t.new, t'.digest, t'.r.rho, t'.r.t, t'.r.name⟩) :: s.disk }
      pure y) { d.saw (t.inputs h common) with traces := d.traces.set c (t.next h common private') } z P ↔ ∀ y z',
        Mk o h M (.reply c common private') z y z' → P y (Wit.Pass.Held.replied o h d c t common private' (t.stores ∧ ∃ b ∈ y, 1 < b.length)) z' := by
    simp only [wq_bind, wq_pass, id]
    refine forall₃_congr fun y z' mk => ?_
    cases y with
    | none => simp [Wit.Pass.Held.replied]
    | some y =>
      by_cases a : t.stores ∧ 1 < y.length
      · simp only [if_pos a, wq_bind, wq_keyHash, wq_modify, wq_pure, Wit.Pass.Held.replied]
        rw [if_pos (by simpa using a)]; rfl
      · simp only [if_neg a, wq_pure, Wit.Pass.Held.replied]
        rw [if_neg (by simpa using a)]
  rw [← fin]
  simp only [Approvals.act, respond, wq_bind, wq_get, e, wq_need, lv, true_implies, not_true, false_implies, and_true]
  rw [wq_ite, and_iff_right fun u => (u.2 (free u.1)).elim, forall_prop_of_true fun u => u.2 (free u.1)]
  by_cases n : t.n = 0
  · rw [if_pos n]; simp only [wq_bind, wq_hashed, wq_modify, wq_ite, Trace.next, Trace.inputs, if_pos n, lv]; exact Iff.rfl
  · rw [if_neg n]; simp only [wq_bind, wq_hashed, wq_modify, wq_pure, wq_ite, Trace.next, Trace.inputs, if_neg n, lv]; exact Iff.rfl
theorem can {p : D G β} {Φ : Option β → Hosts G → τ → Prop} (u : ¬ Wq o h M p d z fun r d' z' => ¬ Φ r d' z') :
    ∃ r d' z', Approvals.Path (Mk o h M) (p d) z (r, d') z' ∧ Φ r d' z' :=
  by_contra fun n => u fun r d' z' t v => n ⟨r, d', z', t, v⟩
end MoulinMajority.ByteMove.Run.Gate
