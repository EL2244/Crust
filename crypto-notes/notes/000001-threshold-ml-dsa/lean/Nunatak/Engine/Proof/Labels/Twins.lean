import Nunatak.Engine.Proof.Labels.Step
/-! # One step of the engine under two hosts

The hook's operations under the two hosts give equal answers, apart from the reads of hidden seeds, which give pairs. Then each
step of the engine gives equal answers and keeps the invariant, or the second run notes a slip. A step that reads seeds draws at
most 195 new pairs. -/
noncomputable section
namespace Nunatak.Engine.Labels
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {F : Field₂} {M : EtaMac} {W : World} {Q σ τ₁ τ₂ : Type} {R : Q → Type}
/-- How a read at a key and name gives the seeds `v` and `v'` and moves the pairs: equal seeds, a pair drawn before, or a new pair
that agrees as the request reads piece `K`. -/
def Next (T T' : Pairs F M) (x : Party × Sid) (K : Piece) (rq : Request) (v v' : Seed F M) : Prop :=
  (v = v' ∧ T' = T) ∨ (T x = some (v, v') ∧ T' = T) ∨ (T x = none ∧ Alike K rq v v' ∧ T' = update T x (some (v, v')))
/-- The operations of a hook under two hosts, on states that hold the same pairs. -/
structure Twins (h : Hook F M W Q R σ) (G₁ : (x : Q) → τ₁ → PMF (R x × τ₁)) (G₂ : (x : Q) → τ₂ → PMF (R x × τ₂))
    (Held : σ → τ₁ → σ → τ₂ → Pairs F M → Prop) (δ : ℝ≥0∞) : Prop where
  ora : ∀ y s₁ t₁ s₂ t₂ T, Held s₁ t₁ s₂ t₂ T →
    Cp G₁ G₂ (fun r r' => r.1.1 = r'.1.1 ∧ Held r.1.2 r.2 r'.1.2 r'.2 T) 0 (h.ora y s₁) t₁ (h.ora y s₂) t₂
  keys : ∀ s₁ t₁ s₂ t₂ T, Held s₁ t₁ s₂ t₂ T → h.hiddenKeys s₁ = h.hiddenKeys s₂
  src : ∀ p o sd K rq s₁ t₁ s₂ t₂ T, (K = 1 → rq.plan.Ok) → (∀ v v', T (p, sd) = some (v, v') → Plain v v') → Held s₁ t₁ s₂ t₂ T →
    Cp G₁ G₂ (fun r r' => ∃ T', Held r.1.2 r.2 r'.1.2 r'.2 T' ∧ Next T T' (p, sd) K rq r.1.1 r'.1.1) δ
      (h.src p o sd s₁) t₁ (h.src p o sd s₂) t₂
  sign : ∀ x s₁ t₁ s₂ t₂ T, Held s₁ t₁ s₂ t₂ T →
    Cp G₁ G₂ (fun r r' => r.1.1 = r'.1.1 ∧ Held r.1.2 r.2 r'.1.2 r'.2 T) 0 (h.sign x s₁) t₁ (h.sign x s₂) t₂
  settle : ∀ seed seed' rq sd z s₁ t₁ s₂ t₂ T, Agree rq sd seed seed' → Held s₁ t₁ s₂ t₂ T →
    Cp G₁ G₂ (fun r r' => r.1.2 = r'.1.2 ∧ Held r.1.1 r.2 r'.1.1 r'.2 T) 0 (h.settle seed rq sd z s₁) t₁ (h.settle seed' rq sd z s₂) t₂

theorem find_nonce {l l' : List (Sid × Seed F M)} (h : List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2.nonce = y.2.nonce) l l') (s : Sid)
    {v v' : Seed F M} (e : v.nonce = v'.nonce) :
    (((l.find? (·.1 = s)).map (·.2)).getD v).nonce = (((l'.find? (·.1 = s)).map (·.2)).getD v').nonce := by
  induction h with
  | nil => exact e
  | cons r _ ih =>
    simp only [List.find?_cons, r.1]
    split
    · exact r.2
    · exact ih

namespace Twins
variable {h : Hook F M W Q R σ} {G₁ : (x : Q) → τ₁ → PMF (R x × τ₁)} {G₂ : (x : Q) → τ₂ → PMF (R x × τ₂)}
  {Held : σ → τ₁ → σ → τ₂ → Pairs F M → Prop} {δ : ℝ≥0∞} (tw : Twins h G₁ G₂ Held δ)
  {s₁ s₂ : σ} {t₁ : τ₁} {t₂ : τ₂} {T : Pairs F M}
include tw
theorem run {α : Type} (p : Ask F M α) (H : Held s₁ t₁ s₂ t₂ T) :
    Cp G₁ G₂ (fun r r' => r.1.1 = r'.1.1 ∧ Held r.1.2 r.2 r'.1.2 r'.2 T) 0 (h.run p s₁) t₁ (h.run p s₂) t₂ := by
  unfold Hook.run
  induction p generalizing s₁ s₂ t₁ t₂ with
  | ret a => exact Cp.ret ⟨rfl, H⟩
  | draw d k ih => exact Cp.draw d fun c => ih c H
  | ask x k ih =>
    refine Cp.seq0 (tw.ora (.inr x) _ _ _ _ _ H) fun a _ b _ r => ?_
    have := ih a.1 r.2
    rwa [show a.1 = b.1 from r.1] at this ⊢
theorem read {N : List (Request × Sid)} {Rd : List Sid} (g : Good N Rd T) (p : Party) (o : Option Request) {sd : Sid}
    (hs : sd ∈ Rd ∨ ∃ rq, (rq, sd) ∈ N) (H : Held s₁ t₁ s₂ t₂ T) :
    Cp G₁ G₂ (fun r r' => PairOk N p sd r.1.1 r'.1.1 ∧ ∃ T', Held r.1.2 r.2 r'.1.2 r'.2 T' ∧ Good N Rd T') δ
      (h.src p o sd s₁) t₁ (h.src p o sd s₂) t₂ := by
  obtain ⟨K, rq, ok, hK⟩ : ∃ (K : Piece) (rq : Request), (K = 1 → rq.plan.Ok) ∧
      ∀ rq', (rq', sd) ∈ N → rq'.plan.Ok → rq' = rq ∧ K = pieceLackedBy rq'.plan.roles p := by
    by_cases c : ∃ rq, (rq, sd) ∈ N ∧ rq.plan.Ok
    · obtain ⟨rq, c1, c2⟩ := c
      exact ⟨_, rq, fun _ => c2, fun rq' c3 _ => by
        obtain rfl : rq' = rq := g.one _ c3 _ c1 rfl
        exact ⟨rfl, rfl⟩⟩
    · exact ⟨2, ⟨⟨1, 0, [], []⟩, 0, 0⟩, fun e => absurd e (by decide), fun rq' c1 c2 => absurd ⟨rq', c1, c2⟩ c⟩
  refine (tw.src p o sd K rq _ _ _ _ _ ok (fun v v' e => (g.table p sd v v' e).2.1) H).mono ?_ le_rfl
  rintro ⟨⟨v, u₁⟩, w₁⟩ ⟨⟨v', u₂⟩, w₂⟩ ⟨T', H', ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, a, rfl⟩⟩
  · obtain rfl : v = v' := e
    exact ⟨⟨(Alike.refl 0 rq v).toPlain, fun _ _ _ => Alike.refl _ _ _⟩, _, H', g⟩
  · exact ⟨(g.table p sd _ _ e).2, _, H', g⟩
  · have ok' : PairOk N p sd v v' := ⟨a.toPlain, fun rq' c1 c2 => by obtain ⟨rfl, rfl⟩ := hK rq' c1 c2; exact a⟩
    refine ⟨ok', _, H', g.one, fun p' sd' x x' e' => ?_⟩
    by_cases c : (p', sd') = (p, sd)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
      rw [update_self] at e'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e')
      exact ⟨hs, ok'⟩
    · rw [update_of_ne c] at e'; exact g.table _ _ _ _ e'
theorem fetch {z : RState F M} (g : Good z.names z.read T) (p : Party) {rq : Request} {sd : Sid} (hn : Named z rq sd)
    (H : Held s₁ t₁ s₂ t₂ T) :
    Cp G₁ G₂ (fun r r' => AlikeAt (pieceLackedBy rq.plan.roles p) rq sd r.1.1 r'.1.1 ∧
      ∃ T', Held r.1.2 r.2 r'.1.2 r'.2 T' ∧ Good z.names z.read T') (65 * δ) (h.fetch p rq sd s₁) t₁ (h.fetch p rq sd s₂) t₂ := by
  have fold : ∀ (l : List (Sid × Fin cap)) (a a' : List (Sid × Seed F M)) (s₁ s₂ : σ) (t₁ : τ₁) (t₂ : τ₂) (T : Pairs F M),
      (∀ o ∈ l, o.1 ∈ z.read) → List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2.nonce = y.2.nonce) a a' → Held s₁ t₁ s₂ t₂ T →
      Good z.names z.read T →
      Cp G₁ G₂ (fun r r' => List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2.nonce = y.2.nonce) r.1.1 r'.1.1 ∧
        ∃ T', Held r.1.2 r.2 r'.1.2 r'.2 T' ∧ Good z.names z.read T') (l.length * δ)
      (l.foldlM (fun (acc : List (Sid × Seed F M) × σ) (x : Sid × Fin cap) => do
        let (v, s) ← h.src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, v)], s)) (a, s₁)) t₁
      (l.foldlM (fun (acc : List (Sid × Seed F M) × σ) (x : Sid × Fin cap) => do
        let (v, s) ← h.src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, v)], s)) (a', s₂)) t₂ := by
    intro l
    induction l with
    | nil => intro a a' s₁ s₂ t₁ t₂ T _ f H g; exact Cp.ret ⟨f, T, H, g⟩
    | cons x l ih =>
      intro a a' s₁ s₂ t₁ t₂ T hl f H g
      simp only [List.foldlM_cons, bind_assoc, pure_bind]
      refine ((tw.read g p none (.inl (hl x List.mem_cons_self)) H).seq fun u w₁ u' w₂ r => ?_).mono (fun _ _ r => r)
        (le_of_eq ?_) (ε := δ + l.length * δ)
      · obtain ⟨r1, T', H', g'⟩ := r
        exact ih _ _ _ _ _ _ T' (fun o ho => hl o (List.mem_cons_of_mem _ ho))
          (List.rel_append f (.cons ⟨rfl, r1.1.nonce⟩ .nil)) H' g'
      · rw [List.length_cons, Nat.cast_succ]; ring
  unfold Hook.fetch
  refine ((tw.read g p (some rq) (.inr ⟨rq, hn.1⟩) H).seq fun u w₁ u' w₂ r => ?_).mono (fun _ _ r => r) ?_
    (ε := δ + rq.plan.old.length * δ)
  · obtain ⟨r1, T', H', g'⟩ := r
    refine (fold _ [] [] _ _ _ _ T' hn.2.2 .nil H' g').seq1 fun o x₁ o' x₂ r' => Cp.ret ⟨⟨?_, fun s => ?_⟩, r'.2⟩
    · simp only [if_true]; exact r1.2 rq hn.1 hn.2.1
    · dsimp only
      split_ifs
      · exact r1.1.nonce
      · exact find_nonce r'.1 s r1.1.nonce
  · have : (rq.plan.old.length : ℝ≥0∞) ≤ 64 := by exact_mod_cast hn.2.1.2.1
    calc δ + rq.plan.old.length * δ ≤ δ + 64 * δ := by gcongr
      _ = 65 * δ := by ring
theorem seedsZ {z : RState F M} (f : Fine z T) (c : Corruption) {rq : Request} {sd : Sid} (hn : Named z rq sd)
    (H : Held s₁ t₁ s₂ t₂ T) :
    Cp G₁ G₂ (fun r r' => Agree rq sd r.1.1 r'.1.1 ∧ r.1.2.1 = r'.1.2.1 ∧ (r'.1.2.1.names = z.names ∧ r'.1.2.1.read = z.read) ∧
      ∃ T', Held r.1.2.2 r.2 r'.1.2.2 r'.2 T' ∧ Fine r'.1.2.1 T') (195 * δ)
      (h.seedsZ c rq sd z s₁) t₁ (h.seedsZ c rq sd z s₂) t₂ := by
  have back : ∀ K : Piece, pieceLackedBy rq.plan.roles (rq.plan.roles (lacking K)) = K := fun K => by simp [pieceLackedBy]
  unfold Hook.seedsZ Hook.seeds
  simp only [bind_assoc, pure_bind]
  rw [show 195 * δ = 65 * δ + (65 * δ + 65 * δ) by ring]
  refine Cp.seq (tw.fetch f.1 _ hn H) ?_
  rintro a _ a' _ ⟨ra, Ta, Ha, ga⟩
  refine Cp.seq (tw.fetch ga _ hn Ha) ?_
  rintro b _ b' _ ⟨rb, Tb, Hb, gb⟩
  refine Cp.seq1 (tw.fetch gb _ hn Hb) ?_
  rintro d _ d' _ ⟨rd, Td, Hd, gd⟩
  rw [back] at ra rb rd
  have ag : Agree rq sd ![a.1, b.1, d.1] ![a'.1, b'.1, d'.1] := fun K => by
    rcases piece_cases K with rfl | rfl | rfl
    exacts [ra, rb, rd]
  have fk : Fine (z.known c rq sd ![a'.1, b'.1, d'.1]) Td := ⟨gd, f.2⟩
  refine Cp.ret ⟨ag, ?_, ⟨?_, ?_⟩, Td, Hd, fk.slip _ _⟩
  · dsimp only
    rw [ag.known, tw.keys _ _ _ _ _ Hd]
  · exact slip_names (z := z.known c rq sd ![a'.1, b'.1, d'.1]) _ _
  · exact slip_read (z := z.known c rq sd ![a'.1, b'.1, d'.1]) _ _
end Twins

/-- The outcome of a step: the second run has noted a slip, or the answers and the engine's states are equal and the invariant
holds. -/
def Out (Held : σ → τ₁ → σ → τ₂ → Pairs F M → Prop) {α : Type} (r : (α × RState F M × σ) × τ₁) (r' : (α × RState F M × σ) × τ₂) :
    Prop := Dead r'.1.2.1 ∨ (r.1.1 = r'.1.1 ∧ r.1.2.1 = r'.1.2.1 ∧ ∃ T, Held r.1.2.2 r.2 r'.1.2.2 r'.2 T ∧ Fine r'.1.2.1 T)

namespace Twins
variable {h : Hook F M W Q R σ} {G₁ : (x : Q) → τ₁ → PMF (R x × τ₁)} {G₂ : (x : Q) → τ₂ → PMF (R x × τ₂)}
  {Held : σ → τ₁ → σ → τ₂ → Pairs F M → Prop} {δ : ℝ≥0∞} (tw : Twins h G₁ G₂ Held δ)
  {s₁ s₂ : σ} {t₁ : τ₁} {t₂ : τ₂} {T : Pairs F M} {z : RState F M}
omit tw in
theorem stay {α : Type} {a : α} {ε : ℝ≥0∞} (H : Held s₁ t₁ s₂ t₂ T) (f : Fine z T) :
    Cp G₁ G₂ (Out Held) ε (pure (a, z, s₁)) t₁ (pure (a, z, s₂)) t₂ := Cp.ret (.inr ⟨rfl, rfl, T, H, f⟩)
omit tw in
theorem gone {α : Type} {ε : ℝ≥0∞} {p₁ p₂ : Prog Q R (α × RState F M × σ)} (d : Leaves (fun r => Dead r.2.1) p₂) :
    Cp G₁ G₂ (Out Held) ε p₁ t₁ p₂ t₂ := Cp.of_leaves d fun _ _ => .inl
omit tw in
theorem named_of {r : Run F M} (hr : RunOk z.names z.read r) {rq : Request} {sd : Sid} (e : r.request = some rq)
    (e' : r.sid = some sd) : Named z rq sd :=
  ⟨(hr.2.2 sd e').elim fun _ d => Option.some.inj (d.1.symm.trans e) ▸ d.2, Run.request_plan e ▸ hr.1, Run.request_plan e ▸ hr.2.1⟩
include tw
theorem takeBody (f : Fine z T) (H : Held s₁ t₁ s₂ t₂ T) (A : Mat) (c : Corruption) (piece : Party → ModPair) (i : ℕ)
    {r : Run F M} (hr : RunOk z.names z.read r) (b : Body F) :
    Cp G₁ G₂ (Out Held) (195 * δ) (z.takeBody h A c piece i r b s₁) t₁ (z.takeBody h A c piece i r b s₂) t₂ := by
  unfold RState.takeBody
  split
  · rename_i rq sd P e1 e2 e3
    refine Cp.ite (fun _ => (tw.seedsZ f c (named_of hr e1 e2) H).seq1 ?_) fun _ => stay H f
    rintro ⟨seed, z₁, u₁⟩ w₁ ⟨seed', z₂, u₂⟩ w₂ ⟨ag, e, ⟨n1, n2⟩, T', H', f'⟩
    dsimp only at ag e n1 n2 H' f' ⊢
    subst e
    rw [ag.take]
    refine (tw.run _ H').seq0 ?_
    rintro ⟨⟨out, st⟩, x₁⟩ y₁ ⟨⟨out', st'⟩, x₂⟩ y₂ ⟨e, H''⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    dsimp only at H'' ⊢
    rw [ag.falseDealerAt, ag.falseSignerAt, (ag _).coins]
    have ok : ∀ (k k' k'' : SlipKind) (p p' p'' : Prop) (d : Bool), Fine ((((z₁.slip k p).slip k' p').slip k'' p'').setRun i
        { r with st := st, done := d }) T' := fun k k' k'' p p' p'' d =>
      (((f'.slip _ _).slip _ _).slip _ _).setRun i (by simp only [slip_names, slip_read, n1, n2]; exact hr)
    cases out with
    | none =>
      refine stay H'' ?_
      split_ifs
      · exact ok _ _ _ _ _ _ _
      · exact ok _ _ _ _ _ _ _
    | some o =>
      refine Cp.ite (fun _ => Cp.ite (fun _ => (tw.settle _ _ _ _ _ _ _ _ _ _ ag H'').seq0 ?_) fun _ => stay H'' (ok _ _ _ _ _ _ _))
        fun _ => stay H'' (ok _ _ _ _ _ _ _)
      rintro ⟨v₁, idx⟩ _ ⟨v₂, idx'⟩ _ ⟨e, H3⟩
      obtain rfl : idx = idx' := e
      exact stay H3 (ok _ _ _ _ _ _ _)
  · exact stay H f
theorem step (f : Fine z T) (H : Held s₁ t₁ s₂ t₂ T) (A : Mat) (c : Corruption) (piece : Party → ModPair) (x : FAsk F M W) :
    Cp G₁ G₂ (Out Held) (x.isRead.toNat * (195 * δ)) (engine h A c piece x (z, s₁)) t₁ (engine h A c piece x (z, s₂)) t₂ := by
  rcases x with y | x
  · refine (tw.ora y _ _ _ _ _ H).seq0 ?_
    rintro ⟨r, u₁⟩ w₁ ⟨r', u₂⟩ w₂ ⟨e, H'⟩
    obtain rfl : r = r' := e
    dsimp only at H' ⊢
    rw [tw.keys _ _ _ _ _ H']
    rcases y with y | y
    · exact stay H' (f.slip _ _)
    cases y with
    | sid rq =>
      rcases f.named rq r with d | d
      · exact gone (d.slip _ _)
      · exact stay H' (d.1.slip _ _)
    | _ => exact stay H' (Fine.slip (by exact f) _ _)
  have one : ((true.toNat : ℕ) : ℝ≥0∞) * (195 * δ) = 195 * δ := by simp
  cases x with
  | start plan =>
    refine Cp.ite (fun hc => Cp.draw _ fun n => stay H (((f.slip _ _).reads plan).add ⟨hc.2.1, fun o ho => ?_, fun _ e => ?_⟩))
      fun _ => stay H f
    · exact List.mem_append_right _ (List.mem_map_of_mem ho)
    · exact absurd e (by simp)
  | join plan n₁ =>
    refine Cp.mono ?_ (fun _ _ r => r) one.ge
    refine Cp.ite (fun hc => Cp.draw _ fun n => (tw.ora _ _ _ _ _ _ H).seq0 ?_) fun _ => stay H f
    rintro ⟨sd, u₁⟩ w₁ ⟨sd', u₂⟩ w₂ ⟨e, H'⟩
    obtain rfl : sd = sd' := e
    rcases (f.slip .fresh (∃ r ∈ z.runs, r.own = n)).named ⟨plan, n₁, n⟩ sd with d | ⟨f', hn, -⟩
    · exact gone (leaves_with (dead_seedsZ h d _ _ _ _) fun _ hx => hx)
    refine (tw.seedsZ f' c (hn hc.2.1) H').seq1 ?_
    rintro ⟨seed, z₁, x₁⟩ y₁ ⟨seed', z₂, x₂⟩ y₂ ⟨ag, e, ⟨n1, n2⟩, T', H2, f2⟩
    dsimp only at ag e n1 n2 H2 f2 ⊢
    subst e
    rw [(ag 1).requestTag]
    refine stay H2 (f2.add ⟨hc.2.1, n2 ▸ (hn hc.2.1).2.2, fun sd' e' => ?_⟩)
    obtain rfl : sd = sd' := Option.some.inj e'
    exact ⟨⟨plan, n₁, n⟩, rfl, n1 ▸ (hn hc.2.1).1⟩
  | adopt i n₂ =>
    refine Cp.mono ?_ (fun _ _ r => r) one.ge
    simp only [engine]
    split
    · rename_i r er
      have hr := f.2 r (List.mem_of_getElem? er)
      refine Cp.ite (fun hc => (tw.ora _ _ _ _ _ _ H).seq0 ?_) fun _ => stay H f
      rintro ⟨sd, u₁⟩ w₁ ⟨sd', u₂⟩ w₂ ⟨e, H'⟩
      obtain rfl : sd = sd' := e
      rcases f.named ⟨r.plan, r.own, n₂⟩ sd with d | ⟨f', hn, -⟩
      · exact gone (leaves_with (dead_seedsZ h d _ _ _ _) fun _ hx => hx)
      refine (tw.seedsZ f' c (hn hr.1) H').seq1 ?_
      rintro ⟨seed, z₁, x₁⟩ y₁ ⟨seed', z₂, x₂⟩ y₂ ⟨ag, e, ⟨n1, n2⟩, T', H2, f2⟩
      dsimp only at ag e n1 n2 H2 f2 ⊢
      subst e
      rw [(ag 0).requestTag]
      refine stay H2 (f2.setRun i ⟨hr.1, n2 ▸ (hn hr.1).2.2, fun sd' e' => ?_⟩)
      obtain rfl : sd = sd' := Option.some.inj e'
      exact ⟨⟨r.plan, r.own, n₂⟩, by simp [Run.request, hc.1], n1 ▸ (hn hr.1).1⟩
    · exact stay H f
  | deal rq a₁ a₂ =>
    refine Cp.mono ?_ (fun _ _ r => r) one.ge
    refine Cp.ite (fun hc => (tw.ora _ _ _ _ _ _ H).seq0 ?_) fun _ => stay H f
    rintro ⟨sd, u₁⟩ w₁ ⟨sd', u₂⟩ w₂ ⟨e, H'⟩
    obtain rfl : sd = sd' := e
    rcases f.named rq sd with d | ⟨f', hn, -⟩
    · exact gone (leaves_with (dead_seedsZ h d _ _ _ _) fun _ hx =>
        leaves_ite (fun _ => leaves_all fun _ => hx) fun _ => hx)
    refine (tw.seedsZ f' c (hn hc.2) H').seq1 ?_
    rintro ⟨seed, z₁, x₁⟩ y₁ ⟨seed', z₂, x₂⟩ y₂ ⟨ag, e, -, T', H2, f2⟩
    dsimp only at ag e H2 f2 ⊢
    subst e
    rw [(ag 0).requestTag, (ag 1).requestTag, dealer_eq (ag 0) (ag 1)]
    refine Cp.ite (fun _ => (tw.run _ H2).seq0 ?_) fun _ => stay H2 f2
    rintro ⟨o, _⟩ _ ⟨o', _⟩ _ ⟨e, H3⟩
    obtain rfl : o = o' := e
    exact stay H3 f2
  | part i x mac =>
    refine Cp.mono ?_ (fun _ _ r => r) one.ge
    simp only [engine]
    split
    · rename_i r er
      have hr := f.2 r (List.mem_of_getElem? er)
      split
      · rename_i rq sd e1 e2
        refine Cp.ite (fun hc => (tw.seedsZ f c (named_of hr e1 e2) H).seq1 ?_) fun _ => stay H f
        rintro ⟨seed, z₁, x₁⟩ y₁ ⟨seed', z₂, x₂⟩ y₂ ⟨ag, e, ⟨n1, n2⟩, T', H2, f2⟩
        dsimp only at ag e n1 n2 H2 f2 ⊢
        subst e
        have ok : ∀ (k : SlipKind) (p : Prop) (st : RunState F M) gs, Fine ((z₁.slip k p).setRun i { r with st := st, gs := gs }) T' :=
          fun k p st gs => (f2.slip _ _).setRun i (by simp only [slip_names, slip_read, n1, n2]; exact hr)
        have lm : ((Run.inputs F M A r rq sd seed).seedD sd).linkMac = ((Run.inputs F M A r rq sd seed').seedD sd).linkMac :=
          (ag _).linkMac
        cases x with
        | inl p =>
          have pd : ((Run.inputs F M A r rq sd seed).seedD sd).padOne = ((Run.inputs F M A r rq sd seed').seedD sd).padOne :=
            (ag _).padOne (by rw [show r.me = 0 from hc.2.2]; rfl)
          dsimp only
          rw [lm, pd, ag.digests, ag.send]
          refine (tw.run _ H2).seq0 ?_
          rintro ⟨m, _⟩ _ ⟨m', _⟩ _ ⟨e, H3⟩
          obtain rfl : m = m' := e
          refine Cp.ite (fun _ => (tw.run _ H3).seq0 ?_) fun _ => stay H3 (ok _ _ _ _)
          rintro ⟨gs, _⟩ _ ⟨gs', _⟩ _ ⟨e, H4⟩
          obtain rfl : gs = gs' := e
          refine Cp.ite (fun _ => (tw.run _ H4).seq0 ?_) fun _ => stay H4 (ok _ _ _ _)
          rintro ⟨o, _⟩ _ ⟨o', _⟩ _ ⟨e, H5⟩
          obtain rfl : o = o' := e
          exact stay H5 (ok _ _ _ _)
        | inr p =>
          have pd : PartTwo.restrict rq (p.restrict rq - padFor ((Run.inputs F M A r rq sd seed).seedD sd) rq) =
              PartTwo.restrict rq (p.restrict rq - padFor ((Run.inputs F M A r rq sd seed').seedD sd) rq) := by
            rw [restrict_sub, restrict_sub]
            exact congrArg _ ((ag _).padTwo (by rw [show r.me = 1 from hc.2.2]; rfl))
          dsimp only
          simp only [pd]
          rw [lm, ag.digests, ag.send]
          refine (tw.run _ H2).seq0 ?_
          rintro ⟨m, _⟩ _ ⟨m', _⟩ _ ⟨e, H3⟩
          obtain rfl : m = m' := e
          refine Cp.ite (fun _ => (tw.run _ H3).seq0 ?_) fun _ => stay H3 (ok _ _ _ _)
          rintro ⟨gs, _⟩ _ ⟨gs', _⟩ _ ⟨e, H4⟩
          obtain rfl : gs = gs' := e
          refine Cp.ite (fun _ => (tw.run _ H4).seq0 ?_) fun _ => stay H4 (ok _ _ _ _)
          rintro ⟨o, _⟩ _ ⟨o', _⟩ _ ⟨e, H5⟩
          obtain rfl : o = o' := e
          exact stay H5 (ok _ _ _ _)
      · exact stay H f
    · exact stay H f
  | body i b =>
    refine Cp.mono ?_ (fun _ _ r => r) one.ge
    simp only [engine]
    split
    · rename_i r er
      split
      · exact Cp.ite (fun _ => tw.takeBody f H _ _ _ _ (f.2 r (List.mem_of_getElem? er)) _) fun _ => stay H f
      · exact stay H f
    · exact stay H f
  | relay i =>
    refine Cp.mono ?_ (fun _ _ r => r) one.ge
    simp only [engine]
    split
    · rename_i r er
      have hr := f.2 r (List.mem_of_getElem? er)
      split
      · refine Cp.ite (fun _ => stay H f) fun _ => ?_
        split
        · split
          · exact Cp.ite (fun _ => tw.takeBody f H _ _ _ _ hr _) fun _ => stay H (f.failRun _ hr)
          · exact stay H f
        · exact stay H f
      · exact stay H f
    · exact stay H f
  | sign x =>
    have sg : ∀ (y : Protocol.Ask M) (ε : ℝ≥0∞), Cp G₁ G₂ (Out Held) ε ((fun r => (r.1, (z, r.2))) <$> h.sign y s₁) t₁
        ((fun r => (r.1, (z, r.2))) <$> h.sign y s₂) t₂ := fun y ε =>
      Cp.map ((tw.sign y _ _ _ _ _ H).mono (fun _ _ r => .inr ⟨r.1, rfl, T, r.2, f⟩) zero_le)
    cases x with
    | batch => exact stay H f
    | nonce => exact stay H f
    | prepare => exact stay H f
    | step1 a m => exact sg (.step1 a m) _
    | step2 a m y => exact sg (.step2 a m y) _
    | step3 a y => exact sg (.step3 a y) _
    | step4 a y => exact sg (.step4 a y) _
    | step5 a y => exact sg (.step5 a y) _
    | close a => exact sg (.close a) _
    | skip a y => exact sg (.skip a y) _
    | abandon p => exact sg (.abandon p) _
  | spoil i =>
    simp only [engine]
    split
    · rename_i r er
      exact Cp.ite (fun _ => stay H (f.failRun _ (f.2 r (List.mem_of_getElem? er)))) fun _ => stay H f
    · exact stay H f
  | view i => exact stay H f
  | onlineKey i =>
    refine Cp.mono ?_ (fun _ _ r => r) one.ge
    simp only [engine]
    split
    · rename_i r er
      split
      · rename_i rq sd e1 e2
        refine (tw.seedsZ f c (named_of (f.2 r (List.mem_of_getElem? er)) e1 e2) H).seq1 ?_
        rintro ⟨seed, z₁, x₁⟩ y₁ ⟨seed', z₂, x₂⟩ y₂ ⟨ag, e, -, T', H2, f2⟩
        dsimp only at ag e H2 f2 ⊢
        subst e
        rw [(ag 2).onlineMac]
        exact stay H2 f2
      · exact stay H f
    · exact stay H f
/-- **A whole run of a forger** over the engine, under the two hosts. -/
theorem serve {α : Type} (A : Mat) (c : Corruption) (piece : Party → ModPair)
    {p : Prog (FAsk F M W) (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) α} {N : ℕ} (hp : p.Calls FAsk.isRead N)
    (f : Fine z T) (H : Held s₁ t₁ s₂ t₂ T) :
    Cp G₁ G₂ (Out Held) (N * (195 * δ)) (p.serve (engine h A c piece) (z, s₁)) t₁ (p.serve (engine h A c piece) (z, s₂)) t₂ := by
  have dead : ∀ (p : Prog (FAsk F M W) (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) α) (u : RState F M × σ), Dead u.1 →
      Leaves (fun r => Dead r.2.1) (p.serve (engine h A c piece) u) := fun p => by
    induction p with
    | ret a => exact fun u d => d
    | draw l k ih => exact fun u d b => ih b u d
    | ask x k ih => exact fun u d => leaves_with (dead_engine h d A c piece x u.2) fun r hr => ih r.1 r.2 hr
  induction p generalizing N z T s₁ s₂ t₁ t₂ with
  | ret a => exact stay H f
  | draw l k ih => exact Cp.draw l fun b => ih b (hp b) f H
  | ask x k ih =>
    refine ((tw.step f H A c piece x).seq (ε' := (N - x.isRead.toNat : ℕ) * (195 * δ)) ?_).mono (fun _ _ r => r) (le_of_eq ?_)
    · rintro ⟨a, z₁, u₁⟩ w₁ ⟨a', z₂, u₂⟩ w₂ (d | ⟨e, e', T', H', f'⟩)
      · exact gone (dead _ _ d)
      · obtain rfl : a = a' := e
        obtain rfl : z₁ = z₂ := e'
        exact ih a (hp.2 a) f' H'
    · rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hp.1]
end Twins
end Nunatak.Engine.Labels
