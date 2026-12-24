import Gyre.Keyed.Proof.TypedDefs
import Common.Tools.Prog
import Common.Tools.Calls
/-! # The record under fixed tables: growth, and what a hashed input means -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {π : Primitives} [Inhabited π.kem.CT] {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

structure Grows (c c' : Core p π) : Prop where
  get : ∀ d, ∀ m ∈ c.get d, c'.get d = some m
  entry : ∀ sid i d, i ∈ p.C → ∀ w ∈ c.wires sid i d, c'.wires sid i d = some w
namespace Grows
variable {c c' c'' : Core p π}
theorem refl (c : Core p π) : Grows c c := ⟨fun _ _ h => h, fun _ _ _ _ _ h => h⟩
theorem trans (a : Grows c c') (b : Grows c' c'') : Grows c c'' :=
  ⟨fun d m h => b.get d m (a.get d m h), fun s i d hi w h => b.entry s i d hi w (a.entry s i d hi w h)⟩
variable (h : Grows c c')
include h
theorem pick {α : Type} (f : Meaning p π → Option α) {d a} (e : (c.get d).bind f = some a) : (c'.get d).bind f = some a := by
  obtain ⟨m, hm, e⟩ := Option.bind_eq_some_iff.1 e
  rw [h.get d m hm]; exact e
theorem parcel {d a} (e : c.parcel d = some a) : c'.parcel d = some a := h.pick _ e
theorem listing {d a} (e : c.listing d = some a) : c'.listing d = some a := h.pick _ e
theorem batch {d a} (e : c.batch d = some a) : c'.batch d = some a := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  simp [Core.batch, h.listing hy]
theorem script {d a} (e : c.script d = some a) : c'.script d = some a := h.pick _ e
theorem label {d a} (e : c.label d = some a) : c'.label d = some a := h.pick _ e
theorem body {d a} (e : c.body d = some a) : c'.body d = some a := h.pick _ e
theorem task {d a} (e : c.task d = some a) : c'.task d = some a := h.pick _ e
theorem claim {b d a} (e : c.claim b d = some a) : c'.claim b d = some a := h.pick _ e
theorem within {b d a} (e : c.within b d = some a) : c'.within b d = some a := by
  simp only [Core.within, Option.map_eq_some_iff, Option.filter_eq_some_iff] at e ⊢
  obtain ⟨y, ⟨hy, hb⟩, e⟩ := e
  exact ⟨y, ⟨h.script hy, hb⟩, e⟩
theorem wire {sid i d l a} (e : c.wire sid i d l = some a) : c'.wire sid i d l = some a := by
  simp only [Core.wire, Option.bind_eq_bind, Option.bind_eq_some_iff] at e ⊢
  obtain ⟨y, hy, x, hx, w, hw, e⟩ := e
  exact ⟨y, h.listing hy, x, hx, w, h.parcel hw, e⟩
end Grows
theorem listing_batch {c : Core p π} {d b o} (e : c.listing d = some (b, o)) : c.batch d = some b := by simp [Core.batch, e]
theorem wire_listed {c : Core p π} {sid i d l a b} (hb : c.batch sid = some b) (e : c.wire sid i d l = some a) : l ∈ roll b.2 := by
  simp only [Core.wire, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨b', o⟩, hy, x, hx, w, hw, u, -, e⟩ := e
  rw [listing_batch hy] at hb; cases hb
  simp [roll, (Option.ite_none_right_eq_some.1 e).1.1]
theorem Grows.wires {c c' : Core p π} (h : Grows c c') {sid i d w} (e : c.wires sid i d = some w) : c'.wires sid i d = some w := by
  by_cases hi : i ∈ p.C
  · exact h.entry _ _ _ hi _ e
  · simp only [Core.wires, hi, if_false] at e ⊢
    split_ifs at e with ha
    obtain ⟨b, hb, h₁, ⟨x, hx, h₂⟩, h₃⟩ := ha
    have same : ∀ l, l ≠ i → c'.wire sid i d l = c.wire sid i d l := fun l hl => by
      by_cases m : l ∈ roll b.2
      · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (h₃ l m hl); rw [hu, h.wire hu]
      · rcases e₁ : c'.wire sid i d l with _ | u
        · rcases e₂ : c.wire sid i d l with _ | u
          · rfl
          · exact absurd (wire_listed hb e₂) m
        · exact absurd (wire_listed (h.batch hb) e₁) m
    rw [if_pos ⟨b, h.batch hb, h₁, ⟨x, hx, h.parcel h₂⟩, fun l m hl => by rw [same l hl]; exact h₃ l m hl⟩, ← e]
    congr 1; funext l
    split_ifs with hl
    exacts [rfl, same l hl]
theorem within_eq {c : Core p π} {d b W} (e : c.script d = some (b, W)) : c.within b d = some W := by simp [Core.within, e]
theorem script_get {c : Core p π} {d b W} : c.script d = some (b, W) ↔ c.get d = some (.script b W) := by
  unfold Core.script; cases c.get d with
  | none => simp
  | some m => cases m <;> simp
theorem script_of_within {c : Core p π} {d b W} (e : c.within b d = some W) : c.script d = some (b, W) := by
  simp only [Core.within, Option.map_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq] at e
  obtain ⟨⟨b', W'⟩, ⟨hy, rfl⟩, rfl⟩ := e
  exact hy

variable (mat Γ H E) in
/-- The record is well formed, and its log is that of the tables. -/
structure Good (g : Tables p π) (r : Rec p π) : Prop where
  wf : Wf mat Γ H E r.1 r.2
  table : ∀ x d k, (x, d, k) ∈ r.2.log → x.digest (g.2 x) = some d
  gam : ∀ d b W, r.1.script d = some (b, W) → ∀ i, ∀ k ∈ W.heads i, k.gamma = g.1 (.deal b i k.wires)
/-- One record comes after another. -/
structure Later (r r' : Rec p π) : Prop where
  grows : Grows r.1 r'.1
  log : ∀ y ∈ r.2.log, y ∈ r'.2.log
  bad : r.2.bad → r'.2.bad
  named : r.2.named ⊆ r'.2.named
  still : ¬ r'.2.bad → ∀ d ∈ r.2.named, r'.1.get d = r.1.get d
theorem Later.refl (r : Rec p π) : Later r r := ⟨.refl _, fun _ h => h, id, fun _ h => h, fun _ _ _ => rfl⟩
theorem Later.trans {r r' r'' : Rec p π} (a : Later r r') (b : Later r' r'') : Later r r'' :=
  ⟨a.grows.trans b.grows, fun y h => b.log y (a.log y h), fun h => b.bad (a.bad h), a.named.trans b.named,
    fun nb d hd => (b.still nb d (a.named hd)).trans (a.still (fun q => nb (b.bad q)) d hd)⟩
variable {g : Tables p π}
theorem val_hash (c : Core p π) (x : Node p π) : val g c (.hash x) = g.2 (.hash x) := rfl
theorem before_means (c : Core p π) (x : In p π) : (c.before x).means = c.means ∧ (c.before x).seen = c.seen := by
  unfold Core.before
  split
  · unfold Core.sight; split_ifs <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem before_get (c : Core p π) (x : In p π) (d) : (c.before x).get d = c.get d := by simp only [Core.get, (before_means c x).1]
theorem get_after {c : Core p π} {x : In p π} {γ v d m} (e : (c.after mat Γ H E x γ v).get d = some m) :
    c.get d = some m ∨ ((x.digest v = some d ∧ x ∉ c.seen) ∧ (c.before x).meaning mat Γ H E γ x = some m) := by
  unfold Core.after at e
  dsimp only at e
  split at e
  · rename_i d' hd
    split_ifs at e with hs
    · exact .inl (by rwa [before_get] at e)
    · simp only [Core.get, List.find?_append, (before_means c x).1] at e ⊢
      cases hf : c.means.find? (·.1 = d) with
      | some y => left; simpa [hf] using e
      | none =>
        right
        cases hm : (c.before x).meaning mat Γ H E γ x with
        | none => simp [hf, hm] at e
        | some m' =>
          simp only [hf, hm, Option.map_some, Option.toList_some, Option.none_or, List.find?_singleton] at e
          split_ifs at e with h
          · simp only [decide_eq_true_eq] at h
            simp only [Option.map_some, Option.some.injEq] at e
            exact ⟨⟨h ▸ hd, (before_means c x).2 ▸ hs⟩, e ▸ rfl⟩
          · simp at e
  · exact .inl (by rwa [before_get] at e)
theorem after_later (hK : Keeps) (ok : p.Ok) (r : Rec p π) (x : In p π) (γ v) : Later r (r.after mat Γ H E x γ v) := by
  have h := (hK p π mat Γ H E r x γ v ok).1
  refine ⟨⟨h.1, h.2.1⟩, h.2.2.2.1, h.2.2.2.2, h.2.2.1, fun nb d hd => ?_⟩
  rcases e : (r.after mat Γ H E x γ v).1.get d with _ | m
  · rcases e' : r.1.get d with _ | m
    · rfl
    · rw [h.1 d m e'] at e; cases e
  · rcases get_after e with q | ⟨⟨q, hs⟩, -⟩
    · exact q.symm
    · exact absurd (by simp [Rec.after, Ghost.step, q, hs, hd]) nb
theorem seen_after {c : Core p π} {x y : In p π} {γ v} (h : y ∈ (c.after mat Γ H E x γ v).seen) : y = x ∨ y ∈ c.seen := by
  simp only [Core.after] at h
  split at h
  · split_ifs at h
    · exact .inr (by rwa [(before_means _ _).2] at h)
    · exact (List.mem_cons.1 h).imp id fun h => by rwa [(before_means _ _).2] at h
  · exact .inr (by rwa [(before_means _ _).2] at h)
theorem log_after {r : Rec p π} {x : In p π} {γ v y} (h : y ∈ (r.after mat Γ H E x γ v).2.log) :
    y ∈ r.2.log ∨ (y.1 = x ∧ x.digest v = some y.2.1) := by
  simp only [Rec.after, Ghost.step] at h
  split at h
  · rename_i d hd
    split_ifs at h
    · exact .inl h
    · rcases List.mem_cons.1 h with rfl | h; exacts [.inr ⟨rfl, hd⟩, .inl h]
  · exact .inl h
/-- Only a first view and a next view mean a transcript. -/
theorem meaning_script {c : Core p π} {γ x b W} (e : c.meaning mat Γ H E γ x = some (.script b W)) :
    (∃ sid D h m, x = .hash (.first sid D h m) ∧ c.batch sid = some b ∧ W = ⟨D, c.heads sid b h γ, []⟩) ∨
      ∃ V ev W', x = .hash (.next V ev) ∧ c.script V = some (b, W') ∧ W = W'.push ev := by
  unfold Core.meaning at e
  split at e
  case h_9 =>
    obtain ⟨b', hb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
    cases e; exact .inl ⟨_, _, _, _, rfl, hb, rfl⟩
  case h_10 => obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 e; cases e; exact .inr ⟨_, _, _, rfl, hy, rfl⟩
  case h_12 =>
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · split_ifs at e <;> simp [Option.bind_eq_some_iff] at e
    · cases e
  case h_13 =>
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    split_ifs at e
    · cases e
    · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
      dsimp only at e
      split_ifs at e <;> simp [Option.bind_eq_some_iff] at e
  all_goals simp [Option.bind_eq_some_iff] at e
theorem after_good (hK : Keeps) (ok : p.Ok) {r : Rec p π} (h : Good mat Γ H E g r) (x : In p π) (γ) (rd : Ready r.1 x)
    (hγ : ∀ sid D hd m b, x = .hash (.first sid D hd m) → r.1.batch sid = some b → ∀ i, ∀ k ∈ hd i, ∀ w ∈ r.1.wires sid i k.digests,
      γ i = g.1 (.deal b i w)) (nb : ¬ (r.after mat Γ H E x γ (val g r.1 x)).2.bad) : Good mat Γ H E g (r.after mat Γ H E x γ (val g r.1 x)) := by
  refine ⟨(hK p π mat Γ H E r x γ _ ok).2.1 h.wf rd nb, fun y d k hy => ?_, fun d b W e i k hk => ?_⟩
  · rcases log_after hy with hy | ⟨rfl, hy⟩
    · exact h.table _ _ _ hy
    · cases y <;> first | exact hy | simp [In.digest] at hy
  · rcases get_after (script_get.1 e) with e | ⟨-, e⟩
    · exact h.gam d b W (script_get.2 e) i k hk
    · rcases meaning_script e with ⟨sid, D, hd, m, rfl, hb, rfl⟩ | ⟨V, ev, W', rfl, hV, rfl⟩
      · obtain ⟨a, ha, hk⟩ := Option.bind_eq_some_iff.1 hk
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hk
        exact hγ _ _ _ _ _ rfl hb i a ha w hw
      · exact h.gam V b W' hV i k hk
/-- After a small step on a node, the node is in the log with its digest. -/
theorem logged_after {r : Rec p π} (h : Good mat Γ H E g r) (x : Node p π) (γ) :
    ∃ k, (.hash x, g.2 (.hash x), k) ∈ (r.after mat Γ H E (.hash x) γ (g.2 (.hash x))).2.log := by
  by_cases hx : In.hash x ∈ r.1.seen
  · obtain ⟨d, k, hd⟩ := (h.wf.seen _).1 hx
    have := h.table _ _ _ hd
    simp only [In.digest, Option.some.injEq] at this
    exact ⟨k, by simpa [Rec.after, Ghost.step, In.digest, hx, this] using hd⟩
  · exact ⟨r.1.seen.length, by simp [Rec.after, Ghost.step, In.digest, hx]⟩
/-- A logged node has its meaning in the present record. -/
theorem means_now {r : Rec p π} (h : Good mat Γ H E g r) {x : Node p π} {d k} (hx : (In.hash x, d, k) ∈ r.2.log) :
    ∃ γ, r.1.get d = (r.1.sized k).meaning mat Γ H E γ (.hash x) :=
  (h.wf.spec _ _ _ hx).elim id fun ⟨_, _, _, _, e, _⟩ => by simp at e
def isFirst : In p π → Prop | .hash (.first ..) => True | _ => False
theorem next_plain {r : Rec p π} {x : In p π} (h : ¬ isFirst x) : r.next mat Γ H E g x = r.after mat Γ H E x 0 (val g r.1 x) := by
  unfold Rec.next expand
  split
  · exact absurd trivial h
  · rfl
/-- A quiet input leaves the record as it is. -/
theorem next_quiet {r : Rec p π} {x : In p π} (q : x.loud = false) : r.next mat Γ H E g x = r := by
  cases x <;> first | rfl | simp [In.loud] at q
theorem steps_seq {α β : Type} (c : Prog (In p π × (Party p → Ext Fq)) (fun y => y.1.Out) α) (f : α → Prog _ _ β) (r : Rec p π) :
    steps mat Γ H E g (c >>= f) r = steps mat Γ H E g (f (steps mat Γ H E g c r).1) (steps mat Γ H E g c r).2 := by
  induction c generalizing r with
  | ret a => rfl
  | draw l k ih => exact ih _ r
  | ask x k ih => exact ih _ _
theorem steps_later (hK : Keeps) (ok : p.Ok) {α : Type} (c : Prog (In p π × (Party p → Ext Fq)) (fun y => y.1.Out) α) (r : Rec p π) :
    Later r (steps mat Γ H E g c r).2 := by
  induction c generalizing r with
  | ret a => exact .refl _
  | draw l k ih => exact ih _ r
  | ask x k ih => exact (after_later hK ok r _ _ _).trans (ih _ _)
theorem next_later (hK : Keeps) (ok : p.Ok) (r : Rec p π) (x : In p π) : Later r (r.next mat Γ H E g x) := steps_later hK ok _ r
theorem steps_seen {α : Type} {c : Prog (In p π × (Party p → Ext Fq)) (fun y => y.1.Out) α} (hc : c.Calls (· matches (.nonce .., _)) 0)
    {r : Rec p π} {n i j e} (h : In.nonce n i j e ∈ (steps mat Γ H E g c r).2.1.seen) : In.nonce n i j e ∈ r.1.seen := by
  induction c generalizing r with
  | ret a => exact h
  | draw l k ih => exact ih _ (hc _) h
  | ask x k ih =>
    refine (seen_after (ih _ ((hc.2 _).mono (by simp)) h)).resolve_left fun q => ?_
    obtain ⟨x, γ⟩ := x; cases q; simpa using hc.1
/-- The challenge of a header is that of the table below. -/
theorem gamma_step (hK : Keeps) (ok : p.Ok) {r : Rec p π} (h : Good mat Γ H E g r) (sid i d)
    (nb : ¬ (r.after mat Γ H E (.hash (.gamma sid i d)) 0 (g.2 (.hash (.gamma sid i d)))).2.bad) :
    let r' := r.after mat Γ H E (.hash (.gamma sid i d)) 0 (g.2 (.hash (.gamma sid i d)))
    Good mat Γ H E g r' ∧ (i ∈ p.C → (r'.1.wires sid i d).isSome) ∧
      ∀ b w, r'.1.batch sid = some b → r'.1.wires sid i d = some w → val g r'.1 (.coin (g.2 (.hash (.gamma sid i d)))) = g.1 (.deal b i w) := by
  intro r'
  have good : Good mat Γ H E g r' := after_good hK ok h (.hash (.gamma sid i d)) 0 trivial (by simp) nb
  obtain ⟨k, hk⟩ := logged_after h (.gamma sid i d) 0
  refine ⟨good, good.wf.sighted _ _ _ _ _ hk, fun b w hb hw => ?_⟩
  obtain ⟨γ, e⟩ := means_now good hk
  have h₁ : (r'.1.sized k).batch sid = some b := hb
  have h₂ : (r'.1.sized k).wires sid i d = some w := hw
  simp only [Core.meaning, h₁, h₂, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at e
  simp only [val, Core.route]; rw [e]; rfl
/-- A logged input of a challenge keeps its meaning, so parcels that are known later were known then. -/
theorem gamma_lasts {r r' : Rec p π} (good : Good mat Γ H E g r) (good' : Good mat Γ H E g r') (L : Later r r') (nb : ¬ r'.2.bad) {sid i d e k b w}
    (hk : (In.hash (.gamma sid i d), e, k) ∈ r.2.log) (hb : r'.1.batch sid = some b) (hw : r'.1.wires sid i d = some w) :
    r.1.get e = some (.dealing b i w) := by
  obtain ⟨γ, e'⟩ := means_now good' (L.log _ hk)
  have h₁ : (r'.1.sized k).batch sid = some b := hb
  have h₂ : (r'.1.sized k).wires sid i d = some w := hw
  simp only [Core.meaning, h₁, h₂, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at e'
  rw [← L.still nb e (good.wf.lt _ _ _ hk).2.1]; exact e'
theorem val_dealing {c : Core p π} {e b i w} (h : c.get e = some (.dealing b i w)) : val g c (.coin e) = g.1 (.deal b i w) := by
  simp only [val, Core.route]; rw [h]; rfl
abbrev Tiny (p : Setup) (π : Primitives) := Prog (In p π × (Party p → Ext Fq)) fun y => y.1.Out
def readGamma (sid : Digest) (i : Party p) (d : List Digest) : Tiny p π (Ext Fq) := do
  let e : Digest ← call (R := fun y : In p π × (Party p → Ext Fq) => y.1.Out) (.hash (.gamma sid i d), 0)
  call (R := fun y : In p π × (Party p → Ext Fq) => y.1.Out) (.coin e, 0)
/-- What is known after the challenges of some headers have been read. -/
theorem gammas_post (hK : Keeps) (ok : p.Ok) (sid) {n : ℕ} (ι : Fin n → Party p) (h : Fin n → Option (Head p)) {r : Rec p π}
    (good : Good mat Γ H E g r) :
    let u := steps mat Γ H E g (each n fun i => (h i).elim (pure 0) fun k => readGamma sid (ι i) k.digests) r
    ¬ u.2.2.bad → Good mat Γ H E g u.2 ∧ ∀ i, ∀ k ∈ h i, (ι i ∈ p.C → (u.2.1.wires sid (ι i) k.digests).isSome) ∧
      ∀ b w, u.2.1.batch sid = some b → u.2.1.wires sid (ι i) k.digests = some w → u.1 i = g.1 (.deal b (ι i) w) := by
  induction n generalizing r with
  | zero => exact fun _ => ⟨good, fun i => i.elim0⟩
  | succ n ih =>
    rw [each_succ]
    simp only [steps_seq]
    intro nb
    have L := steps_later (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) hK ok
      (each n fun i => (h i.succ).elim (pure 0) fun k => readGamma sid (ι i.succ) k.digests)
      (steps mat Γ H E g ((h 0).elim (pure 0) fun k => readGamma sid (ι 0) k.digests) r).2
    have n₁ := fun q => nb (L.bad q)
    rcases h0 : h 0 with _ | k <;> rw [h0] at L n₁ nb
    · obtain ⟨g₂, q⟩ := ih (fun i => ι i.succ) (fun i => h i.succ) good nb
      exact ⟨g₂, fun i => Fin.cases (fun k hk => by rw [h0] at hk; cases hk) q i⟩
    · obtain ⟨g₁, s₁, -⟩ := gamma_step hK ok good sid (ι 0) k.digests n₁
      obtain ⟨m, hm⟩ := logged_after good (.gamma sid (ι 0) k.digests) 0
      obtain ⟨g₂, q⟩ := ih (fun i => ι i.succ) (fun i => h i.succ) g₁ nb
      refine ⟨g₂, fun i => Fin.cases (fun k' hk => ?_) q i⟩
      rw [h0] at hk; cases hk
      refine ⟨fun hc => ?_, fun b w hb hw => val_dealing (gamma_lasts g₁ g₂ L nb hm hb hw)⟩
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (s₁ hc)
      exact Option.isSome_iff_exists.2 ⟨w, L.grows.wires hw⟩
theorem next_first (r : Rec p π) (sid D h m) : r.next mat Γ H E g (.hash (.first sid D h m)) =
    let u := steps mat Γ H E g (each p.N fun i => (h i).elim (pure 0) fun k => readGamma sid i k.digests) r
    u.2.after mat Γ H E (.hash (.first sid D h m)) u.1 (g.2 (.hash (.first sid D h m))) := congrArg Prod.snd (steps_seq _ _ r)
theorem next_good (hK : Keeps) (ok : p.Ok) {r : Rec p π} (h : Good mat Γ H E g r) (x : In p π) (nb : ¬ (r.next mat Γ H E g x).2.bad) :
    Good mat Γ H E g (r.next mat Γ H E g x) := by
  by_cases f : isFirst x
  · rcases x with _ | _ | _ | _ | _ | _ | _ | _ | x | _ <;> try exact f.elim
    cases x <;> try exact f.elim
    rename_i sid D hd m
    rw [next_first] at nb ⊢
    obtain ⟨g₁, q⟩ := gammas_post hK ok sid id hd h fun b => nb ((after_later hK ok _ _ _ _).bad b)
    exact after_good hK ok g₁ (.hash (.first sid D hd m)) _ (fun i hi a ha => (q i a ha).1 hi)
      (fun _ _ _ _ b e hb i k hk w hw => by cases e; exact (q i k hk).2 b w hb hw) nb
  · rw [next_plain f] at nb ⊢
    refine after_good hK ok h x 0 ?_ (by rintro _ _ _ _ _ rfl; exact absurd trivial f) nb
    unfold Ready; split
    · exact absurd trivial f
    · trivial
/-- After a call of the hash, the node is in the log with its digest. -/
theorem logged (hK : Keeps) (ok : p.Ok) {r : Rec p π} (h : Good mat Γ H E g r) (x : Node p π) (nb : ¬ (r.next mat Γ H E g (.hash x)).2.bad) :
    ∃ k, (.hash x, g.2 (.hash x), k) ∈ (r.next mat Γ H E g (.hash x)).2.log := by
  by_cases f : isFirst (In.hash x)
  · cases x <;> try exact f.elim
    rename_i sid D hd m
    rw [next_first] at nb ⊢
    exact logged_after (gammas_post hK ok sid id hd h fun b => nb ((after_later hK ok _ _ _ _).bad b)).1 _ _
  · rw [next_plain f]; exact logged_after h x 0
theorem seen_next {r : Rec p π} {x : In p π} (hx : ∀ n i j e, x ≠ .nonce n i j e) {n i j e}
    (h : In.nonce n i j e ∈ (r.next mat Γ H E g x).1.seen) : In.nonce n i j e ∈ r.1.seen := by
  refine steps_seen ?_ h
  unfold expand; split
  · refine Prog.Calls.bind_le (a := p.N * 0) (b := 0) (.each fun i => ?_) (fun _ => ⟨by simp, fun _ => trivial⟩) (by simp)
    rename_i hd _; cases hd i
    exacts [trivial, ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩]
  · refine ⟨?_, fun _ => trivial⟩
    cases x <;> first | exact absurd rfl (hx _ _ _ _) | simp
end Gyre.Keyed.Typed
