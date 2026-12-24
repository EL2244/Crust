import Nunatak.Engine.Proof.Labels.Games
/-! # The byte game under two hosts for its seeds

The host of the byte game runs the engine, and reads the exchange key of a run's seed `C` to wrap and unwrap bodies. So under
two hosts that answer all calls alike but those for seeds, its steps go as those of the engine, with two more reads. -/
noncomputable section
namespace Nunatak.Engine.Labels
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {F : Field₂} {M : EtaMac} {L : ℕ} {W : World} {Q σ τ₁ τ₂ : Type} {R : Q → Type}
  {G₁ : (x : Q) → τ₁ → PMF (R x × τ₁)} {G₂ : (x : Q) → τ₂ → PMF (R x × τ₂)}
variable (G₁ G₂) in
/-- The program gives equal results under the two hosts and keeps the relation of their states. -/
def Calm (B : τ₁ → τ₂ → Prop) {α : Type} (p : Prog Q R α) : Prop :=
  ∀ t₁ t₂, B t₁ t₂ → Cp G₁ G₂ (fun r r' => r.1 = r'.1 ∧ B r.2 r'.2) 0 p t₁ p t₂
section Calm
variable {B : τ₁ → τ₂ → Prop} {α β : Type}
theorem Calm.ret (a : α) : Calm G₁ G₂ B (pure a) := fun _ _ b => Cp.ret ⟨rfl, b⟩
theorem Calm.seq {p : Prog Q R α} {f : α → Prog Q R β} (h : Calm G₁ G₂ B p) (h' : ∀ a, Calm G₁ G₂ B (f a)) :
    Calm G₁ G₂ B (p >>= f) := fun t₁ t₂ b => (h t₁ t₂ b).seq0 fun a _ a' _ r => by
  obtain rfl : a = a' := r.1
  exact h' a _ _ r.2
variable (C : Wire.Code F M L) {hash : (y : Wire.Hash) → Prog Q R y.Reply} (hh : ∀ y, Calm G₁ G₂ B (hash y))
  {pad : Sid → Signer → Fin 1025 → Prog Q R (Fin L → Fin 256)} (hp : ∀ s i j, Calm G₁ G₂ B (pad s i j))
include hh hp
theorem calm_wrap (k : B32) (v : View F) (b : Body F) : Calm G₁ G₂ B (Wire.wrap C hash k pad v b) :=
  (hh _).seq fun _ => (hh _).seq fun _ => (hp _ _ _).seq fun _ => .ret _
theorem calm_unwrap (k : B32) (v : View F) (x : Bytes) : Calm G₁ G₂ B (Wire.unwrap C hash k pad v x) := by
  unfold Wire.unwrap
  split_ifs
  · exact (hh _).seq fun _ => (hp _ _ _).seq fun _ => (hh _).seq fun _ => .ret _
  · exact .ret _
end Calm

/-- The name on a run's link is the run's name. -/
theorem view_named {z : RState F M} {T : Pairs F M} (f : Fine z T) {i : ℕ} {v : View F} (h : z.runs[i]?.bind Run.view = some v) :
    v.sid ∈ z.read ∨ ∃ rq, (rq, v.sid) ∈ z.names := by
  obtain ⟨r, er, ev⟩ := Option.bind_eq_some_iff.1 h
  unfold Run.view at ev
  split at ev
  · rename_i sd gs e1 e2
    obtain rfl := Option.some.inj ev
    exact .inr (((f.2 r (List.mem_of_getElem? er)).2.2 sd e1).imp fun _ d => d.2)
  · exact absurd ev (by simp)
theorem last_sid {v w : View F} {b : Body F} (h : v.last = some (w, b)) : w.sid = v.sid := by
  obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 h
  rw [← (Prod.mk.inj e).1]

section Host
variable (C : Wire.Code F M L) {h : Hook F M W Q R σ} {hash : (y : Wire.Hash) → Prog Q R y.Reply}
  {pad : Party → Sid → Signer → Fin 1025 → Prog Q R (Fin L → Fin 256)} (A : Mat) (c : Corruption) (piece : Party → ModPair)
theorem dead_answer (i : ℕ) (y : Option (Option (Body F) × Bool)) {u : RState F M × σ} (d : Dead u.1) :
    Leaves (fun r => Dead r.2.1) (Wire.answer C h hash pad i y u) := by
  unfold Wire.answer
  split
  · exact leaves_all fun _ => leaves_all fun _ => d
  · exact d
theorem leaves_map {α β : Type} {P : β → Prop} {p : Prog Q R α} {g : α → β} (l : Leaves (fun a => P (g a)) p) : Leaves P (g <$> p) := by
  rw [map_eq_bind_pure_comp]; exact leaves_with l fun _ a => a
theorem dead_host (x : (W.Q ⊕ Call F M) ⊕ Wire.Ask F M) {u : (RState F M × σ) × Prop} (d : Dead u.1.1) :
    Leaves (fun r => Dead r.2.1.1) (Wire.host C h hash pad A c piece x u) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  rcases x with y | y | ⟨y, hy⟩ | ⟨i, x, mac⟩ | ⟨i, x⟩
  · exact leaves_map (dead_engine h d _ _ _ _ _)
  · refine leaves_all fun _ => ?_
    cases y with
    | name => exact d
    | mac => exact Dead.slip (by exact d) _ _
  · exact leaves_map (dead_engine h d _ _ _ _ _)
  · exact leaves_with (dead_engine h d _ _ _ _ _) fun _ hx => leaves_map (dead_answer C _ _ hx)
  simp only [Wire.host]
  split
  · refine leaves_ite (fun _ => leaves_all fun _ => leaves_all fun o => ?_) fun _ => d
    cases o with
    | none => exact d.failRun _ _
    | some b => exact leaves_with (dead_takeBody h d _ _ _ _ _ _ _) fun _ hx => leaves_map (dead_answer C _ _ hx)
  · exact d
/-- The outcome of a step of the byte game: as `Out`, with equal notes of bodies that were not sent. -/
def OutW (Held : σ → τ₁ → σ → τ₂ → Pairs F M → Prop) {α : Type} (r : (α × (RState F M × σ) × Prop) × τ₁)
    (r' : (α × (RState F M × σ) × Prop) × τ₂) : Prop :=
  Dead r'.1.2.1.1 ∨ (r.1.1 = r'.1.1 ∧ r.1.2.1.1 = r'.1.2.1.1 ∧ r.1.2.2 = r'.1.2.2 ∧
    ∃ T, Held r.1.2.1.2 r.2 r'.1.2.1.2 r'.2 T ∧ Fine r'.1.2.1.1 T)
variable {Held : σ → τ₁ → σ → τ₂ → Pairs F M → Prop} {δ : ℝ≥0∞} (tw : Twins h G₁ G₂ Held δ)
  (hh : ∀ s₁ s₂ T y, Calm G₁ G₂ (fun t₁ t₂ => Held s₁ t₁ s₂ t₂ T) (hash y))
  (hp : ∀ s₁ s₂ T p s i j, Calm G₁ G₂ (fun t₁ t₂ => Held s₁ t₁ s₂ t₂ T) (pad p s i j))
  {s₁ s₂ : σ} {t₁ : τ₁} {t₂ : τ₂} {T : Pairs F M} {z : RState F M}
theorem outW_map {α : Type} {ε : ℝ≥0∞} {p₁ p₂ : Prog Q R (α × RState F M × σ)} (k : Cp G₁ G₂ (Out Held) ε p₁ t₁ p₂ t₂) (f : Prop) :
    Cp G₁ G₂ (OutW Held) ε ((fun r => (r.1, (r.2, f))) <$> p₁) t₁ ((fun r => (r.1, (r.2, f))) <$> p₂) t₂ :=
  Cp.map (k.mono (fun _ _ r => r.imp_right fun r => ⟨r.1, r.2.1, rfl, r.2.2⟩) le_rfl)
include tw hh hp
theorem answer_cp (f : Fine z T) (H : Held s₁ t₁ s₂ t₂ T) (i : ℕ) (y : Option (Option (Body F) × Bool)) :
    Cp G₁ G₂ (Out Held) δ (Wire.answer C h hash pad i y (z, s₁)) t₁ (Wire.answer C h hash pad i y (z, s₂)) t₂ := by
  unfold Wire.answer
  dsimp only
  split
  · rename_i v b e
    obtain ⟨v', e1, e2⟩ := Option.bind_eq_some_iff.1 e
    refine (tw.read f.1 _ none (last_sid e2 ▸ view_named f e1) H).seq1 ?_
    rintro ⟨sd, u₁⟩ w₁ ⟨sd', u₂⟩ w₂ ⟨p, T', H', g⟩
    dsimp only at p H' ⊢
    rw [p.1.exchangeMac]
    refine (calm_wrap C (hh u₁ u₂ T') (hp u₁ u₂ T' _) _ _ _ _ _ H').seq0 ?_
    rintro x _ x' _ ⟨e, H2⟩
    obtain rfl : x = x' := e
    exact Twins.stay H2 ⟨g, f.2⟩
  · exact Twins.stay H f
theorem then_answer {ε : ℝ≥0∞} {p₁ p₂ : Prog Q R (Option (Option (Body F) × Bool) × RState F M × σ)}
    (k : Cp G₁ G₂ (Out Held) ε p₁ t₁ p₂ t₂) (i : ℕ) (f : Prop) :
    Cp G₁ G₂ (OutW Held) (ε + δ) (p₁ >>= fun r => (fun r => (r.1, (r.2, f))) <$> Wire.answer C h hash pad i r.1 r.2) t₁
      (p₂ >>= fun r => (fun r => (r.1, (r.2, f))) <$> Wire.answer C h hash pad i r.1 r.2) t₂ := by
  refine k.seq ?_
  rintro ⟨y, z₁, u₁⟩ w₁ ⟨y', z₂, u₂⟩ w₂ (d | ⟨e, e', T', H', f'⟩)
  · exact outW_map (Twins.gone (dead_answer C _ _ d)) f
  · obtain rfl : y = y' := e
    obtain rfl : z₁ = z₂ := e'
    exact outW_map (answer_cp C tw hh hp f' H' i y) f
theorem host_cp (f : Fine z T) (H : Held s₁ t₁ s₂ t₂ T) (x : (W.Q ⊕ Call F M) ⊕ Wire.Ask F M) (n : Prop) :
    Cp G₁ G₂ (OutW Held) ((Wire.back FAsk.isRead x).toNat * (197 * δ)) (Wire.host C h hash pad A c piece x ((z, s₁), n)) t₁
      (Wire.host C h hash pad A c piece x ((z, s₂), n)) t₂ := by
  have le : ∀ b : Bool, (b.toNat : ℝ≥0∞) * (195 * δ) ≤ b.toNat * (197 * δ) := fun b => by gcongr; norm_num
  have stay : ∀ {α : Type} {a : α} {ε z s₁ s₂ t₁ t₂ T}, Held s₁ t₁ s₂ t₂ T → Fine z T →
      Cp G₁ G₂ (OutW Held) ε (pure (a, (z, s₁), n)) t₁ (pure (a, (z, s₂), n)) t₂ := fun H f => Cp.ret (.inr ⟨rfl, rfl, rfl, _, H, f⟩)
  rcases x with y | y | ⟨y, hy⟩ | ⟨i, x, mac⟩ | ⟨i, x⟩
  · exact (outW_map (tw.step f H A c piece (.inl y)) n).mono (fun _ _ r => r) (le _)
  · simp only [Wire.host]
    rw [tw.keys _ _ _ _ _ H]
    refine (hh s₁ s₂ T y _ _ H).seq0 ?_
    rintro a _ a' _ ⟨e, H'⟩
    obtain rfl : a = a' := e
    cases y with
    | name => exact stay H' f
    | mac => exact stay H' (Fine.slip (by exact f) _ _)
  · exact (outW_map (tw.step f H A c piece (.inr y)) n).mono (fun _ _ r => r) (le _)
  · refine (then_answer C tw hh hp (tw.step f H A c piece (.inr (.part i x mac))) i n).mono (fun _ _ r => r) ?_
    show ((1 : ℕ) : ℝ≥0∞) * (195 * δ) + δ ≤ ((1 : ℕ) : ℝ≥0∞) * (197 * δ)
    calc ((1 : ℕ) : ℝ≥0∞) * (195 * δ) + δ = 196 * δ := by push_cast; ring
      _ ≤ _ := by rw [Nat.cast_one, one_mul]; gcongr; norm_num
  have one : ((Wire.back (W := W) FAsk.isRead (.inr (.bytes (F := F) (M := M) i x))).toNat : ℝ≥0∞) * (197 * δ) = δ + (195 * δ + δ) := by
    rw [show Wire.back (W := W) FAsk.isRead (.inr (.bytes (F := F) (M := M) i x)) = true by simp [Wire.back, FAsk.isRead]]
    push_cast [Bool.toNat_true]; ring
  rw [one]
  simp only [Wire.host]
  split
  · rename_i r v e1 e2
    have hr := f.2 r (List.mem_of_getElem? e1)
    refine Cp.ite (fun _ => (tw.read f.1 _ none (view_named f e2) H).seq ?_) fun _ => stay H f
    rintro ⟨sd, u₁⟩ w₁ ⟨sd', u₂⟩ w₂ ⟨p, T', H', g⟩
    dsimp only at p H' ⊢
    rw [p.1.exchangeMac]
    refine (calm_unwrap C (hh u₁ u₂ T') (hp u₁ u₂ T' _) _ _ _ _ _ H').seq0 ?_
    rintro o _ o' _ ⟨e, H2⟩
    obtain rfl : o = o' := e
    have f' : Fine z T' := ⟨g, f.2⟩
    cases o with
    | none => exact stay H2 (f'.failRun _ hr)
    | some b => exact then_answer C tw hh hp (tw.takeBody f' H2 A c piece i hr b) i _
  · exact stay H f
theorem serve_cp {α : Type} {p : Prog ((W.Q ⊕ Call F M) ⊕ Wire.Ask F M) (Two (Two W.R (Call.Reply F M)) (Wire.Ask.Reply F M)) α}
    {N : ℕ} (hN : p.Calls (Wire.back FAsk.isRead) N) (f : Fine z T) (H : Held s₁ t₁ s₂ t₂ T) (n : Prop) :
    Cp G₁ G₂ (OutW Held) (N * (197 * δ)) (p.serve (Wire.host C h hash pad A c piece) ((z, s₁), n)) t₁
      (p.serve (Wire.host C h hash pad A c piece) ((z, s₂), n)) t₂ := by
  have dead : ∀ (p : Prog ((W.Q ⊕ Call F M) ⊕ Wire.Ask F M) (Two (Two W.R (Call.Reply F M)) (Wire.Ask.Reply F M)) α)
      (u : (RState F M × σ) × Prop), Dead u.1.1 → Leaves (fun r => Dead r.2.1.1) (p.serve (Wire.host C h hash pad A c piece) u) :=
    fun p => by
      induction p with
      | ret a => exact fun u d => d
      | draw l k ih => exact fun u d b => ih b u d
      | ask x k ih => exact fun u d => leaves_with (dead_host C A c piece x d) fun r hr => ih r.1 r.2 hr
  induction p generalizing N z T s₁ s₂ t₁ t₂ n with
  | ret a => exact Cp.ret (.inr ⟨rfl, rfl, rfl, T, H, f⟩)
  | draw l k ih => exact Cp.draw l fun b => ih b (hN b) f H n
  | ask x k ih =>
    refine ((host_cp C A c piece tw hh hp f H x n).seq (ε' := (N - (Wire.back FAsk.isRead x).toNat : ℕ) * (197 * δ)) ?_).mono
      (fun _ _ r => r) (le_of_eq ?_)
    · rintro ⟨a, ⟨z₁, u₁⟩, n₁⟩ w₁ ⟨a', ⟨z₂, u₂⟩, n₂⟩ w₂ (d | ⟨e, e', e'', T', H', f'⟩)
      · exact Cp.of_leaves (dead _ _ d) fun _ _ => .inl
      · obtain rfl : a = a' := e
        obtain rfl : z₁ = z₂ := e'
        obtain rfl : n₁ = n₂ := e''
        exact ih a (hN.2 a) f' H' _
    · rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hN.1]
end Host

section Play
variable [EarlyRule] (c : Corruption) (C : Wire.Code F M L) (Fw : PairKey → Sid → Wire.Record F M L)
  {lift : (y : W.Q ⊕ Call F M) → Prog Q R (Two W.R (Call.Reply F M) y)} {hash : (y : Wire.Hash) → Prog Q R y.Reply}
  {seed : Party → Sid → Prog Q R (Seed F M)} {pad : Party → Sid → Signer → Fin 1025 → Prog Q R (Fin L → Fin 256)}
  {Bs : Pairs F M → τ₁ → τ₂ → Prop} {δ : ℝ≥0∞} (hl : ∀ T y, Calm G₁ G₂ (Bs T) (lift y))
  (hs : ∀ p sd K rq T t₁ t₂, (K = 1 → rq.plan.Ok) → Bs T t₁ t₂ →
    Cp G₁ G₂ (fun r r' => ∃ T', Bs T' r.2 r'.2 ∧ Next T T' (p, sd) K rq r.1 r'.1) δ (seed p sd) t₁ (seed p sd) t₂)
/-- The states of the byte game's hook agree, apart from the seeds that they note. -/
def Noted (s₁ s₂ : RandState F M) : Prop := s₁.proto = s₂.proto ∧ s₁.readSeeds = s₂.readSeeds ∧ s₁.hiddenKeys = s₂.hiddenKeys
omit [EarlyRule] in
theorem Noted.note {s₁ s₂ : RandState F M} (n : Noted s₁ s₂) (p : Party) (o : Option Request) (sd : Sid) {v v' : Seed F M}
    (a : Plain v v') : Noted (Wire.note s₁ p o sd v) (Wire.note s₂ p o sd v') := by
  unfold Wire.note
  cases o with
  | none => exact n
  | some rq =>
    dsimp only
    rw [n.2.1]
    split_ifs
    · exact ⟨n.1, rfl, n.2.2⟩
    · exact ⟨n.1, rfl, by simp only [n.2.2, keysOf, a.linkMac, a.salt, a.exchangeMac]⟩
include hl hs
theorem wire_twins (a s piece keys) : Twins (Wire.hook W c Fw lift seed a s piece keys) G₁ G₂
    (fun s₁ t₁ s₂ t₂ T => Noted s₁ s₂ ∧ Bs T t₁ t₂) δ where
  ora := by
    intro y s₁ t₁ s₂ t₂ T h
    dsimp only [Wire.hook]
    exact Cp.map ((hl T y t₁ t₂ h.2).mono (fun _ _ r => ⟨r.1, h.1, r.2⟩) le_rfl)
  keys := fun _ _ _ _ _ h => h.1.2.2
  src := by
    rintro p o sd K rq s₁ t₁ s₂ t₂ T ok pl ⟨n, b⟩
    dsimp only [Wire.hook]
    refine Cp.ite (fun _ => Cp.map ((hs p sd K rq T t₁ t₂ ok b).mono ?_ le_rfl)) fun _ => Cp.ret ⟨T, ⟨n, b⟩, .inl ⟨rfl, rfl⟩⟩
    rintro ⟨v, _⟩ ⟨v', _⟩ ⟨T', h1, h2⟩
    refine ⟨T', ⟨n.note p o sd ?_, h1⟩, h2⟩
    rcases h2 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
    · exact e ▸ (Alike.refl 0 rq v).toPlain
    · exact pl _ _ e
    · exact e.toPlain
  sign := by
    rintro x s₁ t₁ s₂ t₂ T ⟨n, b⟩
    dsimp only [Wire.hook]
    rw [n.1]
    exact Cp.map (Cp.mono (Cp.alike (B := Bs T) (fun y t₁ t₂ b => hl T (.inl y) t₁ t₂ b) _ b)
      (fun u u' r => ⟨show u.1.1 = u'.1.1 from r.1 ▸ rfl, ⟨show u.1.2 = u'.1.2 from r.1 ▸ rfl, n.2⟩, r.2⟩) le_rfl)
  settle := by
    rintro seed seed' rq sd z s₁ t₁ s₂ t₂ T ag ⟨n, b⟩
    dsimp only [Wire.hook]
    rw [ag.records, n.1]
    exact Cp.ret ⟨rfl, ⟨rfl, n.2⟩, b⟩
theorem play_cp (hh : ∀ T y, Calm G₁ G₂ (Bs T) (hash y)) (hp : ∀ T p s i j, Calm G₁ G₂ (Bs T) (pad p s i j)) (strong : Bool)
    {B : Wire.Forger F M W} {N : ℕ} (hB : ∀ x, (B.rest x).Calls (Wire.back FAsk.isRead) N) {t₁ : τ₁} {t₂ : τ₂}
    (h0 : Bs (fun _ => none) t₁ t₂) :
    Cp G₁ G₂ (fun r r' => r'.1 ∨ (r.1 = r'.1 ∧ ∃ T, Bs T r.2 r'.2)) (N * (197 * δ))
      (Wire.play W c C Fw lift hash seed pad strong B) t₁ (Wire.play W c C Fw lift hash seed pad strong B) t₂ := by
  have up : ∀ {α : Type} {p : Prog Q R α} {T} (s₁ s₂ : RandState F M), Calm G₁ G₂ (Bs T) p →
      Calm G₁ G₂ (fun t₁ t₂ => Noted s₁ s₂ ∧ Bs T t₁ t₂) p := fun _ _ k t₁ t₂ b =>
    (k t₁ t₂ b.2).mono (fun _ _ r => ⟨r.1, b.1, r.2⟩) le_rfl
  unfold Wire.play
  refine Cp.seq0 (Cp.alike (B := Bs fun _ => none) (fun y => hl _ (.inl y)) _ h0) ?_
  rintro a t₁ a' t₂ ⟨e, b⟩
  obtain rfl : a = a' := e
  refine Cp.draw _ fun s => Cp.seq0 (Cp.alike (B := Bs fun _ => none) (fun y => hl _ (.inl y)) _ b) ?_
  rintro ⟨named, keys, x⟩ t₁ y t₂ ⟨e, b⟩
  obtain rfl : (named, keys, x) = y := e
  have f0 : Fine (RState.init F M) fun _ => none :=
    ⟨⟨fun _ h => absurd h List.not_mem_nil, fun _ _ _ _ h => absurd h (by simp)⟩, fun _ h => absurd h List.not_mem_nil⟩
  refine Cp.seq1 (serve_cp C _ c _ (wire_twins c Fw hl hs _ _ _ _) (fun _ _ T y => up _ _ (hh T y))
    (fun _ _ T p s i j => up _ _ ?_) (hB x) f0 ⟨⟨rfl, rfl, rfl⟩, b⟩ False) ?_
  · split_ifs
    · exact hp T p s i j
    · exact .ret _
  rintro ⟨o, ⟨z, st⟩, n⟩ t₁ ⟨o', ⟨z', st'⟩, n'⟩ t₂ (d | ⟨e, e', e'', T, ⟨nt, b⟩, -⟩)
  · exact Cp.of_leaves (P := fun r => r) (leaves_all fun _ => Or.inr (Or.inl d)) fun _ _ => .inl
  obtain rfl : o = o' := e
  obtain rfl : z = z' := e'
  obtain rfl : n = n' := e''
  dsimp only at nt ⊢
  rw [nt.1]
  refine Cp.seq0 (Cp.alike (B := Bs T) (fun y => hl _ (.inl y)) _ b) ?_
  rintro k t₁ k' t₂ ⟨e, b⟩
  obtain rfl : k = k' := e
  exact Cp.ret (.inr ⟨rfl, T, b⟩)
end Play
end Nunatak.Engine.Labels
