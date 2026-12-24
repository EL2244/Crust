import MoulinMajority.Proof.KemApart
import MoulinMajority.Proof.KemBefore
import MoulinMajority.Proof.KemSeedCount
import MoulinMajority.Proof.KemSeedPlay
import MoulinMajority.Proof.KemSeedStream
open Common.Hop Shared.Gauss
noncomputable section
namespace MoulinMajority.KemSeed
open Classical Function Shared.Games Common Shared.Gauss.Tool.Hyb
open Common (Layer Game Nothing)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

def hostB (x : SecretCall G) (s : Safe G) : Sf G (x.Reply × Safe G) :=
  (SafeS.answer k s x).via (route (fun z => .ask z .ret) fun _ => sample (unif Stream))
def Alike (s s' : Safe G) : Prop := s.pk = s'.pk ∧ s.kems = s'.kems ∧ s.pairs = s'.pairs ∧ s.names = s'.names
def LowAlike (q q' : Low G) : Prop := q.1.1 = q'.1.1 ∧ q.1.2.length = q'.1.2.length ∧ q.2 = q'.2

def merge (a v : Stream) (pos : ℕ) : Stream := fun i => if i.val < pos then a i else v i
def KeysOk (s : Safe G) (q : Low G) : Prop := ∀ h, s.pk h = (k.K.gen (q.1.1 h)).1

theorem read_merge {a v : Stream} {pos n : ℕ} (h : pos + n ≤ 2 ^ 25) :
    (merge a v pos).read pos n = List.ofFn (piece pos n v) := by
  apply List.ext_getElem
  · simp [Stream.read]
  · intro i h1 h2
    have hi : pos + i < 2 ^ 25 := by simp [Stream.read] at h1; omega
    simp only [Stream.read, List.getElem_map, List.getElem_range, List.getElem_ofFn, piece, Moulin.Engine.nth, hi, dif_pos, merge]
    rw [if_neg (by simp)]

theorem avg_merge_read (a : Stream) {pos n : ℕ} (h : pos + n ≤ 2 ^ 25) (Φ : Bytes → Stream → ℝ≥0∞) :
    avg (unif Stream) (fun v => Φ ((merge a v pos).read pos n) (merge a v pos)) =
      avg (unif (Fin n → Fin 256)) (fun c => avg (unif Stream) fun v => Φ (List.ofFn c) (merge a (patch pos n v c) pos)) := by
  let e : Stream × (Fin n → Fin 256) ≃ Stream × (Fin n → Fin 256) :=
    Involutive.toPerm (fun x => (patch pos n x.1 x.2, piece pos n x.1)) fun x => by
      simp only [piece_patch h, patch_patch h]
  have one : avg (unif Stream) (fun v => Φ ((merge a v pos).read pos n) (merge a v pos)) =
      avg (unif (Stream × (Fin n → Fin 256))) (fun x => Φ (List.ofFn (piece pos n x.1)) (merge a x.1 pos)) := by
    rw [avg_prod]; simp only [Tool.Hyb.avg_const, read_merge h]
  rw [one, ← avg_equiv e]
  have two (x : Stream × (Fin n → Fin 256)) : Φ (List.ofFn (piece pos n (e x).1)) (merge a (e x).1 pos) =
      Φ (List.ofFn x.2) (merge a (patch pos n x.1 x.2) pos) := by
    show Φ (List.ofFn (piece pos n (patch pos n x.1 x.2))) (merge a (patch pos n x.1 x.2) pos) = _
    rw [piece_patch h]
  simp only [two]
  rw [avg_prod, avg_comm]

theorem merge_step {n} (a v0 v : Stream) (c : Fin n → Fin 256) (pos : ℕ) :
    merge (merge a (patch pos n v0 c) pos) v (pos + n) = merge a (patch pos n v c) pos := by
  funext i
  simp only [merge, patch]
  by_cases h1 : i.val < pos
  · rw [if_pos (by omega), if_pos h1, if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : i.val < pos + n
    · rw [if_pos h2, if_neg h1, dif_pos ⟨by omega, h2⟩, dif_pos ⟨by omega, h2⟩]
    · rw [if_neg h2, dif_neg (by omega), if_neg h1]

theorem merge_patch_zero {n} (v0 v : Stream) (c : Fin n → Fin 256) : merge (patch 0 n v0 c) v (0 + n) = patch 0 n v c := by
  have := merge_step (0 : Stream) v0 v c 0
  have m0 : ∀ a w : Stream, merge a w 0 = w := fun a w => funext fun i => if_neg (Nat.not_lt_zero _)
  simp only [m0] at this
  exact this

theorem law_dec_false (own : ℕ → Bool) (h : Party G) (ct : Bytes) (r : KemState G) :
    KemHyb.law k false own (.dec h ct) r =
      PMF.pure ((List.ofFn (k.K.dec (k.K.gen (r.1 h)).2 ct), (r.2.find? fun y => decide (y.1 = h ∧ y.2.1 = ct)).isSome), r) := by
  simp only [KemHyb.law]
  rcases r.2.find? (fun y => decide (y.1 = h ∧ y.2.1 = ct)) with _ | a <;> simp

theorem getD_ofFn {n : ℕ} (c : Fin n → Fin 256) : (fun x : Fin n => (List.ofFn c).getD (↑x) 0) = c := by
  funext x; simp

theorem avg_read0 (n : ℕ) (h : n ≤ 2 ^ 25) (Φ : Bytes → Stream → ℝ≥0∞) :
    avg (unif Stream) (fun v => Φ (v.read 0 n) v) =
      avg (unif (Fin n → Fin 256)) (fun c => avg (unif Stream) fun v => Φ (List.ofFn c) (patch 0 n v c)) := by
  have m0 : ∀ a v : Stream, merge a v 0 = v := fun a v => funext fun i => if_neg (Nat.not_lt_zero _)
  have := avg_merge_read (0 : Stream) (pos := 0) (n := n) (by simpa using h) Φ
  simpa only [m0] using this

abbrev Hb := Tool.Hyb.both (KemHyb.law k false fun _ => true) Fun.law

def isRing : KemCall G ⊕ Fun → Bool | .inl _ => true | .inr _ => false

theorem val_fun {γ : Type} (P : Sf G γ) (hP : Law.Calls isRing P 0) (GB GF : γ → Low G → ℝ≥0∞) (r r' : KemState G)
    (hG : ∀ c (T : Tab Fun.Ans), GB c (r, T) = GF c (r', T)) (T : Tab Fun.Ans) :
    val (Hb k) GB P (r, T) = val (Hb k) GF P (r', T) := by
  induction P generalizing T with
  | ret a => simp only [Tool.Hyb.val_ret]; exact hG a T
  | draw μ f ih => simp only [Tool.Hyb.val_draw]; exact KemHyb.avg_congr fun c hc => ih c (hP c hc) T
  | ask z f ih =>
    rcases z with y | y
    · exact absurd hP.1 (by simp [isRing])
    · simp only [Tool.Hyb.val_ask, Tool.Hyb.both, Tool.Hyb.avg_map]
      exact congrArg _ (funext fun a => ih _ (hP.2 _) _)

theorem avg_val_comm {β σ' : Type} {Q : Type} {R : Q → Type} (μ : PMF β) (h : (x : Q) → σ' → PMF (R x × σ'))
    {γ : Type} (F : β → γ → σ' → ℝ≥0∞) (p : Prog Q R γ) (t : σ') :
    avg μ (fun v => val h (F v) p t) = val h (fun a t => avg μ fun v => F v a t) p t := by
  simp only [val]; exact avg_comm _ _ _

theorem val_ask_ret {Q : Type} {R : Q → Type} {σ' γ : Type} (h : (x : Q) → σ' → PMF (R x × σ')) (fin : γ → σ' → ℝ≥0∞)
    (z : Q) (g : R z → γ) (t : σ') :
    val h fin (.ask z fun y => .ret (g y)) t = val h (fun b t => fin (g b) t) (.ask z .ret) t := by
  simp only [Tool.Hyb.val_ask, Tool.Hyb.val_ret]

theorem pvia_pure {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {γ : Type} (h : (x : Q) → Prog Q' R' (R x)) (a : γ) :
    (pure a : Prog Q R γ).via h = pure a := rfl

theorem hostB_lift (x : SecretCall G) (t : Safe G) (hx : SafeS.answer k t x = lift (Safe.answer k true t x)) :
    hostB k x t = Safe.answer k true t x := by
  rw [hostB, hx, lift_route, pvia_self]

theorem step (x : SecretCall G) (KB KF : x.Reply × Safe G → Low G → ℝ≥0∞)
    (hK : ∀ r (t t' : Safe G) (q1 q1' : Low G), Alike t t' → LowAlike q1 q1' → KeysOk k t q1 →
      avg (unif Stream) (fun v => KB (r, { t with u := merge t.u v t.pos }) q1) = KF (r, t') q1')
    (s s' : Safe G) (q q' : Low G) (hs : Alike s s') (hq : LowAlike q q') (hk : KeysOk k s q) :
    avg (unif Stream) (fun v => val (Hb k) KB (hostB k x { s with u := merge s.u v s.pos }) q) =
      val (Hb k) KF (Safe.answer k false s' x) q' := by
  cases x with
  | hedge y n =>
    have e : ∀ t, hostB k (.hedge y n) t = Safe.answer k true t (.hedge y n) := fun t => hostB_lift k _ t rfl
    simp only [e, Safe.answer, val_pure]
    exact hK () { s with hedge := (y, n) } { s' with hedge := (y, n) } q q' hs hq hk
  | disclose n set =>
    have e : ∀ t, hostB k (.disclose n set) t = Safe.answer k true t (.disclose n set) := fun t => hostB_lift k _ t rfl
    simp only [e, Safe.answer, val_pure]
    rw [← hs.2.2.2]
    exact hK _ s s' q q' hs hq hk
  | hash y =>
    have e : ∀ t, hostB k (.hash y) t = Safe.answer k true t (.hash y) := fun t => hostB_lift k _ t rfl
    simp only [e, Safe.answer, val_ask_ret]
    rw [avg_val_comm]
    obtain ⟨r, T⟩ := q
    obtain ⟨r', T'⟩ := q'
    obtain ⟨h1, h2, h3⟩ := hq
    dsimp only at h1 h2 h3
    subst h3
    refine val_fun k _ ?_ _ _ r r' (fun c T => hK _ s s' (r, T) (r', T) hs ⟨h1, h2, rfl⟩ hk) T
    exact ⟨le_rfl, fun _ => trivial⟩
  | ask f =>
    have e : ∀ t, hostB k (.ask f) t = Safe.answer k true t (.ask f) := fun t => hostB_lift k _ t rfl
    simp only [e, Safe.answer, val_ask_ret]
    rw [avg_val_comm]
    obtain ⟨r, T⟩ := q
    obtain ⟨r', T'⟩ := q'
    obtain ⟨h1, h2, h3⟩ := hq
    dsimp only at h1 h2 h3
    subst h3
    refine val_fun k _ ?_ _ _ r r' (fun c T => hK _ s s' (r, T) (r', T) hs ⟨h1, h2, rfl⟩ hk) T
    exact ⟨le_rfl, fun _ => trivial⟩
  | run n y =>
    have e : ∀ t, hostB k (.run n y) t = Safe.answer k true t (.run n y) := fun t => hostB_lift k _ t rfl
    have hp : Safe.prfAt (G := G) (s'.pairs.getD n []) "run" y = Safe.prfAt (G := G) (s.pairs.getD n []) "run" y := by rw [hs.2.2.1]
    have hl : s'.names.length = s.names.length := by rw [hs.2.2.2]
    simp only [e, Safe.answer, val_map]
    rw [avg_val_comm, hp, hl]
    obtain ⟨r, T⟩ := q
    obtain ⟨r', T'⟩ := q'
    obtain ⟨h1, h2, h3⟩ := hq
    dsimp only at h1 h2 h3
    subst h3
    refine val_fun k _ ?_ _ _ r r' (fun c T => hK _ { s with names := s.names ++ [c.read 0 64] }
      { s' with names := s'.names ++ [c.read 0 64] } (r, T) (r', T) ⟨hs.1, hs.2.1, hs.2.2.1, by simp [hs.2.2.2]⟩
      ⟨h1, h2, rfl⟩ hk) T
    exact ⟨le_rfl, fun _ => trivial⟩
  | tag n y =>
    have e : ∀ t, hostB k (.tag n y) t = Safe.answer k true t (.tag n y) := fun t => hostB_lift k _ t rfl
    have hp : Safe.prfAt (G := G) (s'.pairs.getD n []) "echo" y = Safe.prfAt (G := G) (s.pairs.getD n []) "echo" y := by rw [hs.2.2.1]
    simp only [e, Safe.answer, val_map]
    rw [avg_val_comm, hp]
    obtain ⟨r, T⟩ := q
    obtain ⟨r', T'⟩ := q'
    obtain ⟨h1, h2, h3⟩ := hq
    dsimp only at h1 h2 h3
    subst h3
    refine val_fun k _ ?_ _ _ r r' (fun c T => hK _ s s' (r, T) (r', T) hs ⟨h1, h2, rfl⟩ hk) T
    exact ⟨le_rfl, fun _ => trivial⟩
  | check n y τ =>
    have e : ∀ t, hostB k (.check n y τ) t = Safe.answer k true t (.check n y τ) := fun t => hostB_lift k _ t rfl
    have hp : Safe.prfAt (G := G) (s'.pairs.getD n []) "echo" y = Safe.prfAt (G := G) (s.pairs.getD n []) "echo" y := by rw [hs.2.2.1]
    simp only [e, Safe.answer, val_map]
    rw [avg_val_comm, hp]
    obtain ⟨r, T⟩ := q
    obtain ⟨r', T'⟩ := q'
    obtain ⟨h1, h2, h3⟩ := hq
    dsimp only at h1 h2 h3
    subst h3
    refine val_fun k _ ?_ _ _ r r' (fun c T => hK _ s s' (r, T) (r', T) hs ⟨h1, h2, rfl⟩ hk) T
    exact ⟨le_rfl, fun _ => trivial⟩
  | commitHash n key y =>
    have e : ∀ t, hostB k (.commitHash n key y) t = Safe.answer k true t (.commitHash n key y) := fun t => hostB_lift k _ t rfl
    have hp : Safe.gAt (G := G) (if key then "key" else "seed") (s'.names.getD n [] :: y) =
        Safe.gAt (G := G) (if key then "key" else "seed") (s.names.getD n [] :: y) := by rw [hs.2.2.2]
    simp only [e, Safe.answer, val_map]
    rw [avg_val_comm, hp]
    obtain ⟨r, T⟩ := q
    obtain ⟨r', T'⟩ := q'
    obtain ⟨h1, h2, h3⟩ := hq
    dsimp only at h1 h2 h3
    subst h3
    refine val_fun k _ ?_ _ _ r r' (fun c T => hK _ s s' (r, T) (r', T) hs ⟨h1, h2, rfl⟩ hk) T
    exact ⟨le_rfl, fun _ => trivial⟩
  | onlinePad n y h =>
    have e : ∀ t, hostB k (.onlinePad n y h) t = Safe.answer k true t (.onlinePad n y h) := fun t => hostB_lift k _ t rfl
    have hp : Safe.prfAt (G := G) (s'.pairs.getD n []) "pad" (y ++ [le 8 (modulus h)]) =
        Safe.prfAt (G := G) (s.pairs.getD n []) "pad" (y ++ [le 8 (modulus h)]) := by rw [hs.2.2.1]
    simp only [e, Safe.answer, Safe.drawn, val_map]
    rw [avg_val_comm, hp]
    obtain ⟨r, T⟩ := q
    obtain ⟨r', T'⟩ := q'
    obtain ⟨h1, h2, h3⟩ := hq
    dsimp only at h1 h2 h3
    subst h3
    refine val_fun k _ ?_ _ _ r r' (fun c T => hK _ s s' (r, T) (r', T) hs ⟨h1, h2, rfl⟩ hk) T
    exact ⟨le_rfl, fun _ => trivial⟩
  | dither n y r0 =>
    have e : ∀ t, hostB k (.dither n y r0) t = Safe.answer k true t (.dither n y r0) := fun t => hostB_lift k _ t rfl
    have hp : (each 8 fun j => Safe.gAt (G := G) "dither" (s'.names.getD n [] :: y ++ [le 2 j])) =
        each 8 fun j => Safe.gAt (G := G) "dither" (s.names.getD n [] :: y ++ [le 2 j]) := by rw [hs.2.2.2]
    simp only [e, Safe.answer, val_map]
    rw [avg_val_comm, hp]
    obtain ⟨r, T⟩ := q
    obtain ⟨r', T'⟩ := q'
    obtain ⟨h1, h2, h3⟩ := hq
    dsimp only at h1 h2 h3
    subst h3
    refine val_fun k _ ?_ _ _ r r' (fun c T => hK _ s s' (r, T) (r', T) hs ⟨h1, h2, rfl⟩ hk) T
    exact Law.calls_mono (calls_each 8 _ fun j => calls_one isRing _) (by simp)
  | source =>
    simp only [hostB, SafeS.answer, SafeS.source, pvia_map, Prog.via, route, Safe.answer, Safe.source, val_map,
      Bool.false_eq_true, if_false, val_pure, val_bind', val_sample, Tool.Hyb.val_ret, Tool.Hyb.avg_const]
    have m0 : ∀ a v : Stream, merge a v 0 = v := fun a v => funext fun i => if_neg (Nat.not_lt_zero _)
    have := hK () { s with hedge := (s.hedge.1, s.hedge.2 + 1), pos := 0 } s' q q' hs hq hk
    simp only [m0] at this
    exact this
  | nonce =>
    have m0 : ∀ a v : Stream, merge a v 0 = v := fun a v => funext fun i => if_neg (Nat.not_lt_zero _)
    simp only [hostB, SafeS.answer, SafeS.next, SafeS.source, pvia_map, Safe.answer, Safe.next, val_map,
      Bool.false_eq_true, if_false, fresh, val_sample]
    by_cases hp : 2 ^ 25 < s.pos + 64
    · simp only [hp, if_true, Prog.via, route, val_bind', val_sample, Tool.Hyb.val_ret, Tool.Hyb.avg_const]
      have e := avg_merge_read s.u (pos := 0) (n := 64) (by norm_num) (fun r w =>
        KB (r, { s with hedge := (s.hedge.1, s.hedge.2 + 1), u := w, pos := 0 + 64 }) q)
      simp only [m0] at e
      refine e.trans (congrArg _ (funext fun c => ?_))
      have := hK (List.ofFn c) { s with hedge := (s.hedge.1, s.hedge.2 + 1), u := patch 0 64 0 c, pos := 0 + 64 } s' q q'
        hs hq hk
      rw [show patch 0 64 (0 : Stream) c = merge s.u (patch 0 64 0 c) 0 from (m0 _ _).symm] at this
      dsimp only at this
      simp only [merge_step] at this
      simp only [m0] at this
      exact this
    · simp only [hp, if_false, pvia_pure, val_pure]
      have hle : s.pos + 64 ≤ 2 ^ 25 := by omega
      refine (avg_merge_read s.u hle (fun r w => KB (r, { s with u := w, pos := s.pos + 64 }) q)).trans
        (congrArg _ (funext fun c => ?_))
      have := hK (List.ofFn c) { s with u := merge s.u (patch s.pos 64 0 c) s.pos, pos := s.pos + 64 } s' q q' hs hq hk
      dsimp only at this
      simp only [merge_step] at this
      exact this
  | seed =>
    have m0 : ∀ a v : Stream, merge a v 0 = v := fun a v => funext fun i => if_neg (Nat.not_lt_zero _)
    have hl : s'.names.length = s.names.length := by rw [hs.2.2.2]
    have al : ∀ c : Bytes, Alike { s with names := s.names ++ [c] } { s' with names := s'.names ++ [c] } :=
      fun c => ⟨hs.1, hs.2.1, hs.2.2.1, by simp [hs.2.2.2]⟩
    simp only [hostB, SafeS.answer, SafeS.next, SafeS.source, pvia_map, Safe.answer, Safe.next, val_map,
      Bool.false_eq_true, if_false, fresh, val_sample, hl]
    by_cases hp : 2 ^ 25 < s.pos + 64
    · simp only [hp, if_true, Prog.via, route, val_bind', val_sample, Tool.Hyb.val_ret, Tool.Hyb.avg_const]
      have e := avg_merge_read s.u (pos := 0) (n := 64) (by norm_num) (fun r w => KB (s.names.length, { s with hedge := (s.hedge.1, s.hedge.2 + 1), u := w, pos := 0 + 64, names := s.names ++ [r] }) q)
      simp only [m0] at e
      refine e.trans (congrArg _ (funext fun c => ?_))
      let t : Safe G := { s with hedge := (s.hedge.1, s.hedge.2 + 1), u := merge s.u (patch 0 64 0 c) 0, pos := 0 + 64, names := s.names ++ [List.ofFn c] }
      have := hK s.names.length t { s' with names := s'.names ++ [List.ofFn c] } q q' (al _) hq hk
      dsimp only [t] at this
      simp only [merge_step] at this
      simp only [m0] at this
      exact this
    · simp only [hp, if_false, pvia_pure, val_pure]
      have hle : s.pos + 64 ≤ 2 ^ 25 := by omega
      refine (avg_merge_read s.u hle (fun r w => KB (s.names.length, { s with u := w, pos := s.pos + 64, names := s.names ++ [r] }) q)).trans (congrArg _ (funext fun c => ?_))
      let t : Safe G := { s with u := merge s.u (patch s.pos 64 0 c) s.pos, pos := s.pos + 64, names := s.names ++ [List.ofFn c] }
      have := hK s.names.length t { s' with names := s'.names ++ [List.ofFn c] } q q' (al _) hq hk
      dsimp only [t] at this
      simp only [merge_step] at this
      exact this
  | draws n x =>
    have e : ∀ t, hostB k (.draws n x) t = Safe.answer k true t (.draws n x) := fun t => hostB_lift k _ t rfl
    simp only [e, Safe.answer]
    rcases hx : x.input with _ | y0
    · simp only [Option.elim, val_pure]
      exact hK _ s s' q q' hs hq hk
    · have hp : Safe.gAt (G := G) y0.1 (s'.names.getD n [] :: y0.2) = Safe.gAt (G := G) y0.1 (s.names.getD n [] :: y0.2) := by
        rw [hs.2.2.2]
      simp only [Option.elim, Safe.drawn, val_map]
      rw [avg_val_comm, hp]
      obtain ⟨r, T⟩ := q
      obtain ⟨r', T'⟩ := q'
      obtain ⟨h1, h2, h3⟩ := hq
      dsimp only at h1 h2 h3
      subst h3
      refine val_fun k _ ?_ _ _ r r' (fun c T => hK _ s s' (r, T) (r', T) hs ⟨h1, h2, rfl⟩ hk) T
      exact ⟨le_rfl, fun _ => trivial⟩
  | refused n x =>
    have e : ∀ t, hostB k (.refused n x) t = Safe.answer k true t (.refused n x) := fun t => hostB_lift k _ t rfl
    obtain ⟨r, T⟩ := q
    obtain ⟨r', T'⟩ := q'
    obtain ⟨h1, h2, h3⟩ := hq
    dsimp only at h1 h2 h3
    subst h3
    rcases x with x | ⟨y, h⟩ <;> simp only [e, Safe.answer]
    · rcases hx : x.input with _ | y0
      · simp only [Option.elim, val_pure]
        exact hK _ s s' (r, T) (r', T) hs ⟨h1, h2, rfl⟩ hk
      · simp only [Option.elim, val_map]
        rw [avg_val_comm, ← hs.2.2.2]
        refine val_fun k _ ?_ _ _ r r' (fun c T => hK _ s s' (r, T) (r', T) hs ⟨h1, h2, rfl⟩ hk) T
        exact ⟨le_rfl, fun _ => trivial⟩
    · simp only [val_map]
      rw [avg_val_comm, ← hs.2.2.1]
      refine val_fun k _ ?_ _ _ r r' (fun c T => hK _ s s' (r, T) (r', T) hs ⟨h1, h2, rfl⟩ hk) T
      exact ⟨le_rfl, fun _ => trivial⟩
  | wideMask =>
    have m0 : ∀ a v : Stream, merge a v 0 = v := fun a v => funext fun i => if_neg (Nat.not_lt_zero _)
    have lt : ¬ (2 ^ 25 < 0 + 64) := by norm_num
    simp only [hostB, SafeS.answer, SafeS.next, SafeS.source, pvia_bind, pvia_map, Safe.answer, Safe.next, Safe.source,
      Bool.false_eq_true, if_false, fresh, Prog.via, route, val_bind, val_map, val_sample, Tool.Hyb.val_ret, val_pure, lt,
      pvia_pure, lift_route, pvia_self, Tool.Hyb.avg_const, val_bind']
    have e := avg_merge_read s.u (pos := 0) (n := 64) (by norm_num) (fun r w => val (Hb k) (fun b t => KB (wideOf b, { s with hedge := (s.hedge.1, s.hedge.2 + 1), u := w, pos := 0 + 64 }) t) (each 4 fun j => Safe.gAt "draw" [r, text "wide", le 2 ↑j]) q)
    simp only [m0] at e
    refine e.trans (congrArg _ (funext fun c => ?_))
    rw [avg_val_comm]
    obtain ⟨r, T⟩ := q
    obtain ⟨r', T'⟩ := q'
    obtain ⟨h1, h2, h3⟩ := hq
    dsimp only at h1 h2 h3
    subst h3
    refine val_fun k _ ?_ _ _ r r' (fun b T => ?_) T
    · exact Law.calls_mono (calls_each 4 _ fun j => calls_one isRing _) (by simp)
    · let t : Safe G := { s with hedge := (s.hedge.1, s.hedge.2 + 1), u := patch 0 64 0 c, pos := 0 + 64 }
      have := hK (wideOf b) t s' (r, T) (r', T) hs ⟨h1, h2, rfl⟩ hk
      dsimp only [t] at this
      simp only [merge_patch_zero] at this
      exact this
  | outside h ct y =>
    have e : ∀ t, hostB k (.outside h ct y) t = Safe.answer k true t (.outside h ct y) := fun t => hostB_lift k _ t rfl
    simp only [e, Safe.answer, Safe.ringed, val_bind, Tool.Hyb.val_ask, Tool.Hyb.both, law_dec_false, PMF.pure_map, avg_pure,
      val_map, Tool.Hyb.val_ret]
    rw [avg_val_comm, ← hq.1]
    obtain ⟨r, T⟩ := q
    obtain ⟨r', T'⟩ := q'
    obtain ⟨h1, h2, h3⟩ := hq
    dsimp only at h1 h2 h3 ⊢
    subst h3
    refine val_fun k _ ?_ _ _ r r' (fun c T => hK _ s s' (r, T) (r', T) hs ⟨h1, h2, rfl⟩ hk) T
    exact ⟨le_rfl, fun _ => trivial⟩
  | pair h ct n x y =>
    have e : ∀ t, hostB k (.pair h ct n x y) t = Safe.answer k true t (.pair h ct n x y) := fun t => hostB_lift k _ t rfl
    have hp : Safe.prfAt (G := G) (s'.kems.getD n []) "pair" x = Safe.prfAt (G := G) (s.kems.getD n []) "pair" x := by
      rw [hs.2.1]
    have hl : s'.pairs.length = s.pairs.length := by rw [hs.2.2.1]
    simp only [e, Safe.answer, Safe.ringed, val_bind, Tool.Hyb.val_ask, Tool.Hyb.both, law_dec_false, PMF.pure_map, avg_pure,
      Tool.Hyb.val_ret, val_pure]
    rw [← hq.1, hp, hl]
    simp only [avg_val_comm]
    obtain ⟨r, T⟩ := q
    obtain ⟨r', T'⟩ := q'
    obtain ⟨h1, h2, h3⟩ := hq
    dsimp only at h1 h2 h3 ⊢
    subst h3
    refine val_fun k _ ?_ _ _ r r' (fun c T => ?_) T
    · exact ⟨le_rfl, fun _ => trivial⟩
    · refine val_fun k _ ?_ _ _ r r' (fun d T => hK _ { s with pairs := s.pairs ++ [xor64 c d] }
        { s' with pairs := s'.pairs ++ [xor64 c d] } (r, T) (r', T) ⟨hs.1, hs.2.1, by simp [hs.2.2.1], hs.2.2.2⟩
        ⟨h1, h2, rfl⟩ hk) T
      exact ⟨le_rfl, fun _ => trivial⟩
  | enc h =>
    have hl : s'.kems.length = s.kems.length := by rw [hs.2.1]
    have al : ∀ c : Bytes, Alike { s with kems := s.kems ++ [c] } { s' with kems := s'.kems ++ [c] } :=
      fun c => ⟨hs.1, by simp [hs.2.1], hs.2.2.1, hs.2.2.2⟩
    simp only [hostB, SafeS.answer, SafeS.next, SafeS.source, pvia_bind, pvia_map, Safe.answer, Safe.next, Safe.source,
      Bool.false_eq_true, if_false, fresh, val_bind, val_map, val_sample, lift_route, pvia_self, hl]
    rcases h with h | key
    · simp only [Sum.elim_inl, Safe.ringed, Tool.Hyb.val_ask, Tool.Hyb.both, Tool.Hyb.avg_map, KemHyb.law, Sum.isRight_inl, or_false,
        if_true, if_false, Bool.false_eq_true, Tool.Hyb.val_ret]
      obtain ⟨⟨w, l⟩, T⟩ := q
      obtain ⟨⟨w', l'⟩, T'⟩ := q'
      obtain ⟨h1, h2, h3⟩ := hq
      dsimp only at h1 h2 h3 hk ⊢
      subst h1 h3
      by_cases cap : l.length < k.m ∧ k.host h = h
      · have cap' : l'.length < k.m ∧ k.host h = h := h2 ▸ cap
        simp only [cap, cap']
        by_cases hp : 2 ^ 25 < s.pos + 32
        · have m0 : ∀ a v : Stream, merge a v 0 = v := fun a v => funext fun i => if_neg (Nat.not_lt_zero _)
          simp only [hp, if_true, Prog.via, route, val_bind', val_sample, Tool.Hyb.val_ret, cap.1, and_self, Tool.Hyb.avg_map, hk h,
            Tool.Hyb.avg_const, val_pure]
          rw [avg_comm]
          refine (congrArg _ (funext fun (m : Coins × Coins) => avg_read0 32 (by norm_num) (fun r w0 => KB (some ((k.K.enc (k.K.gen (w h)).1 fun x => r.getD (↑x) 0).1, s.kems.length), { s with hedge := (s.hedge.1, s.hedge.2 + 1), u := w0, pos := 0 + 32, kems := s.kems ++ [List.ofFn (k.K.enc (k.K.gen (w h)).1 fun x => r.getD (↑x) 0).2] }) ((w, l ++ [(h, (k.K.enc (k.K.gen (w h)).1 m.1).1, List.ofFn (k.K.enc (k.K.gen (w h)).1 m.1).2)]), T)))).trans ?_
          simp only [getD_ofFn]
          have st : ∀ (m : Coins × Coins) (c : Coins), avg (unif Stream) (fun v => KB (some ((k.K.enc (k.K.gen (w h)).1 c).1, s.kems.length), { s with hedge := (s.hedge.1, s.hedge.2 + 1), u := patch 0 32 v c, pos := 0 + 32, kems := s.kems ++ [List.ofFn (k.K.enc (k.K.gen (w h)).1 c).2] }) ((w, l ++ [(h, (k.K.enc (k.K.gen (w h)).1 m.1).1, List.ofFn (k.K.enc (k.K.gen (w h)).1 m.1).2)]), T)) = KF (some ((k.K.enc (k.K.gen (w h)).1 c).1, s.kems.length), { s' with kems := s'.kems ++ [List.ofFn (k.K.enc (k.K.gen (w h)).1 c).2] }) ((w, l' ++ [(h, (k.K.enc (k.K.gen (w h)).1 c).1, List.ofFn (k.K.enc (k.K.gen (w h)).1 c).2)]), T) := by
            intro m c
            let t : Safe G := { s with hedge := (s.hedge.1, s.hedge.2 + 1), u := patch 0 32 0 c, pos := 0 + 32, kems := s.kems ++ [List.ofFn (k.K.enc (k.K.gen (w h)).1 c).2] }
            have := hK (some ((k.K.enc (k.K.gen (w h)).1 c).1, s.kems.length)) t { s' with kems := s'.kems ++ [List.ofFn (k.K.enc (k.K.gen (w h)).1 c).2] } ((w, l ++ [(h, (k.K.enc (k.K.gen (w h)).1 m.1).1, List.ofFn (k.K.enc (k.K.gen (w h)).1 m.1).2)]), T) ((w, l' ++ [(h, (k.K.enc (k.K.gen (w h)).1 c).1, List.ofFn (k.K.enc (k.K.gen (w h)).1 c).2)]), T) (al _) ⟨rfl, by simp [h2], rfl⟩ hk
            dsimp only [t] at this
            simp only [merge_patch_zero] at this
            exact this
          simp only [st, Tool.Hyb.avg_const]
          exact (KemHyb.avg_fst (β := Coins) (fun c => KF (some ((k.K.enc (k.K.gen (w h)).1 c).1, s.kems.length), { s' with kems := s'.kems ++ [List.ofFn (k.K.enc (k.K.gen (w h)).1 c).2] }) ((w, l' ++ [(h, (k.K.enc (k.K.gen (w h)).1 c).1, List.ofFn (k.K.enc (k.K.gen (w h)).1 c).2)]), T))).symm
        · simp only [hp, if_false, pvia_pure, val_pure, cap.1, and_self, if_true, Tool.Hyb.avg_map, hk h, Tool.Hyb.avg_const]
          have hle : s.pos + 32 ≤ 2 ^ 25 := by omega
          rw [avg_comm]
          refine (congrArg _ (funext fun (m : Coins × Coins) => avg_merge_read s.u hle (fun r w0 => KB (some ((k.K.enc (k.K.gen (w h)).1 fun x => r.getD (↑x) 0).1, s.kems.length), { s with u := w0, pos := s.pos + 32, kems := s.kems ++ [List.ofFn (k.K.enc (k.K.gen (w h)).1 fun x => r.getD (↑x) 0).2] }) ((w, l ++ [(h, (k.K.enc (k.K.gen (w h)).1 m.1).1, List.ofFn (k.K.enc (k.K.gen (w h)).1 m.1).2)]), T)))).trans ?_
          simp only [getD_ofFn]
          have st : ∀ (m : Coins × Coins) (c : Coins), avg (unif Stream) (fun v => KB (some ((k.K.enc (k.K.gen (w h)).1 c).1, s.kems.length), { s with u := merge s.u (patch s.pos 32 v c) s.pos, pos := s.pos + 32, kems := s.kems ++ [List.ofFn (k.K.enc (k.K.gen (w h)).1 c).2] }) ((w, l ++ [(h, (k.K.enc (k.K.gen (w h)).1 m.1).1, List.ofFn (k.K.enc (k.K.gen (w h)).1 m.1).2)]), T)) = KF (some ((k.K.enc (k.K.gen (w h)).1 c).1, s.kems.length), { s' with kems := s'.kems ++ [List.ofFn (k.K.enc (k.K.gen (w h)).1 c).2] }) ((w, l' ++ [(h, (k.K.enc (k.K.gen (w h)).1 c).1, List.ofFn (k.K.enc (k.K.gen (w h)).1 c).2)]), T) := by
            intro m c
            let t : Safe G := { s with u := merge s.u (patch s.pos 32 0 c) s.pos, pos := s.pos + 32, kems := s.kems ++ [List.ofFn (k.K.enc (k.K.gen (w h)).1 c).2] }
            have := hK (some ((k.K.enc (k.K.gen (w h)).1 c).1, s.kems.length)) t { s' with kems := s'.kems ++ [List.ofFn (k.K.enc (k.K.gen (w h)).1 c).2] } ((w, l ++ [(h, (k.K.enc (k.K.gen (w h)).1 m.1).1, List.ofFn (k.K.enc (k.K.gen (w h)).1 m.1).2)]), T) ((w, l' ++ [(h, (k.K.enc (k.K.gen (w h)).1 c).1, List.ofFn (k.K.enc (k.K.gen (w h)).1 c).2)]), T) (al _) ⟨rfl, by simp [h2], rfl⟩ hk
            dsimp only [t] at this
            simp only [merge_step] at this
            exact this
          simp only [st, Tool.Hyb.avg_const]
          exact (KemHyb.avg_fst (β := Coins) (fun c => KF (some ((k.K.enc (k.K.gen (w h)).1 c).1, s.kems.length), { s' with kems := s'.kems ++ [List.ofFn (k.K.enc (k.K.gen (w h)).1 c).2] }) ((w, l' ++ [(h, (k.K.enc (k.K.gen (w h)).1 c).1, List.ofFn (k.K.enc (k.K.gen (w h)).1 c).2)]), T))).symm
      · have cap' : ¬ (l'.length < k.m ∧ k.host h = h) := h2 ▸ cap
        by_cases hp : 2 ^ 25 < s.pos + 32
        · have m0 : ∀ a v : Stream, merge a v 0 = v := fun a v => funext fun i => if_neg (Nat.not_lt_zero _)
          simp only [hp, if_true, Prog.via, route, val_bind', val_sample, Tool.Hyb.val_ret, cap, cap', if_false, avg_pure, val_pure, Tool.Hyb.avg_const]
          have e := avg_merge_read s.u (pos := 0) (n := 32) (by norm_num) (fun _ w0 => KB (none, { s with hedge := (s.hedge.1, s.hedge.2 + 1), u := w0, pos := 0 + 32 }) ((w, l), T))
          simp only [m0] at e
          refine e.trans ((congrArg _ (funext fun c => ?_)).trans (Tool.Hyb.avg_const _ _))
          let t : Safe G := { s with hedge := (s.hedge.1, s.hedge.2 + 1), u := patch 0 32 0 c, pos := 0 + 32 }
          have := hK none t s' ((w, l), T) ((w, l'), T) hs ⟨rfl, h2, rfl⟩ hk
          dsimp only [t] at this
          simp only [merge_patch_zero] at this
          exact this
        · simp only [hp, if_false, pvia_pure, val_pure, cap, cap', avg_pure, Tool.Hyb.avg_const]
          have hle : s.pos + 32 ≤ 2 ^ 25 := by omega
          refine (avg_merge_read s.u hle (fun _ w0 => KB (none, { s with u := w0, pos := s.pos + 32 }) ((w, l), T))).trans
            ((congrArg _ (funext fun c => ?_)).trans (Tool.Hyb.avg_const _ _))
          let t : Safe G := { s with u := merge s.u (patch s.pos 32 0 c) s.pos, pos := s.pos + 32 }
          have := hK none t s' ((w, l), T) ((w, l'), T) hs ⟨rfl, h2, rfl⟩ hk
          dsimp only [t] at this
          simp only [merge_step] at this
          exact this
    · simp only [Sum.elim_inr, val_pure, if_true, Sum.isRight_inr, or_true, id_eq]
      by_cases hp : 2 ^ 25 < s.pos + 32
      · have m0 : ∀ a v : Stream, merge a v 0 = v := fun a v => funext fun i => if_neg (Nat.not_lt_zero _)
        simp only [hp, if_true, Prog.via, route, val_bind', val_sample, Tool.Hyb.val_ret, Tool.Hyb.avg_const]
        have e := avg_merge_read s.u (pos := 0) (n := 32) (by norm_num) (fun r w => KB (some ((k.K.enc key fun x => r.getD (↑x) 0).1, s.kems.length), { s with hedge := (s.hedge.1, s.hedge.2 + 1), u := w, pos := 0 + 32, kems := s.kems ++ [List.ofFn (k.K.enc key fun x => r.getD (↑x) 0).2] }) q)
        simp only [m0] at e
        refine e.trans (congrArg _ (funext fun c => ?_))
        let t : Safe G := { s with hedge := (s.hedge.1, s.hedge.2 + 1), u := patch 0 32 0 c, pos := 0 + 32, kems := s.kems ++ [List.ofFn (k.K.enc key fun x => (List.ofFn c).getD (↑x) 0).2] }
        have := hK (some ((k.K.enc key fun x => (List.ofFn c).getD (↑x) 0).1, s.kems.length)) t
          { s' with kems := s'.kems ++ [List.ofFn (k.K.enc key fun x => (List.ofFn c).getD (↑x) 0).2] } q q' (al _) hq hk
        dsimp only [t] at this
        simp only [merge_patch_zero] at this
        exact this
      · simp only [hp, if_false, pvia_pure, val_pure]
        have hle : s.pos + 32 ≤ 2 ^ 25 := by omega
        refine (avg_merge_read s.u hle (fun r w => KB (some ((k.K.enc key fun x => r.getD (↑x) 0).1, s.kems.length), { s with u := w, pos := s.pos + 32, kems := s.kems ++ [List.ofFn (k.K.enc key fun x => r.getD (↑x) 0).2] }) q)).trans (congrArg _ (funext fun c => ?_))
        let t : Safe G := { s with u := merge s.u (patch s.pos 32 0 c) s.pos, pos := s.pos + 32, kems := s.kems ++ [List.ofFn (k.K.enc key fun x => (List.ofFn c).getD (↑x) 0).2] }
        have := hK (some ((k.K.enc key fun x => (List.ofFn c).getD (↑x) 0).1, s.kems.length)) t
          { s' with kems := s'.kems ++ [List.ofFn (k.K.enc key fun x => (List.ofFn c).getD (↑x) 0).2] } q q' (al _) hq hk
        dsimp only [t] at this
        simp only [merge_step] at this
        exact this

theorem blank_main (p : Prog (SecretCall G) SecretCall.Reply Bool) (s s' : Safe G) (q q' : Low G) (hs : Alike s s') (hq : LowAlike q q')
    (hk : KeysOk k s q) :
    avg (unif Stream) (fun v => val (hostLaw k (hostB k)) (fun b _ => indB b) p ({ s with u := merge s.u v s.pos }, q)) =
      val (hostLaw k fun x s => s.answer k false x) (fun b _ => indB b) p (s', q') := by
  induction p generalizing s s' q q' with
  | ret a => simp only [Tool.Hyb.val_ret, Tool.Hyb.avg_const]
  | draw r f ih =>
    simp only [Tool.Hyb.val_draw]
    rw [avg_comm]
    exact congrArg _ (funext fun c => ih c s s' q q' hs hq hk)
  | ask x f ih =>
    simp only [Tool.Hyb.val_ask, hostLaw, Tool.Hyb.avg_map]
    exact step k x (fun a q1 => val (hostLaw k (hostB k)) (fun b _ => indB b) (f a.1) (a.2, q1))
      (fun a q1 => val (hostLaw k fun x s => s.answer k false x) (fun b _ => indB b) (f a.1) (a.2, q1))
      (fun r t t' q1 q1' h1 h2 h3 => ih r t t' q1 q1' h1 h2 h3) s s' q q' hs hq hk

theorem blank_eq' (C : Linking.Caller G) :
    Game.chance ((safeB k).comp (kemGame k)) C = Game.chance ((safe k false).comp (kemGame k)) C := by
  rw [safeB_mk, safe_mk, chance_mk, chance_mk]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun x => ?_))
  have e : val (hostLaw k (hostB k)) (fun b _ => indB b) (C (KemHyb.keysOf k x))
      ({ pk := KemHyb.keysOf k x }, (x, []), fun _ => none) =
      avg (unif Stream) (fun v => val (hostLaw k (hostB k)) (fun b _ => indB b) (C (KemHyb.keysOf k x))
        ({ ({ pk := KemHyb.keysOf k x } : Safe G) with
          u := merge ({ pk := KemHyb.keysOf k x } : Safe G).u v ({ pk := KemHyb.keysOf k x } : Safe G).pos }, (x, []),
          fun _ => none)) := by
    refine (Tool.Hyb.avg_const _ _).symm.trans (congrArg _ (funext fun v => ?_))
    have : merge ({ pk := KemHyb.keysOf k x } : Safe G).u v ({ pk := KemHyb.keysOf k x } : Safe G).pos =
        ({ pk := KemHyb.keysOf k x } : Safe G).u := funext fun i => if_pos i.2
    rw [this]
  refine e.trans ?_
  exact blank_main k _ _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ fun _ => rfl
end MoulinMajority.KemSeed
