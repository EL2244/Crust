import Gyre.Party.Many.Proof.Tables
import Gyre.Party.Bridge.Proof.DeliverValues
import Gyre.Records.Proof.TypedEval
/-! # The oracles on bytes read the typed table, and calm typed code has a value -/
noncomputable section
namespace Gyre.Party.Many
variable [Width]
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party)
open Gyre.Keyed (Key Digest)
open Gyre.Records (Seeds Service Book)
open Gyre.Records.Typed (In Node Code Calm reads)
variable {p : Setup} {κ : Fixed} {K : ℕ} {α β : Type} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table}

export Gyre.Party.Bridge (half_lift length_word)
theorem at_encode {y : In p (primitives p κ K)} {l b} (h : encode κ K wd y = some (l, b)) :
    ∃ r, (glued κ wd gt gp).at l b = lift κ K y l (gt y) r := by
  have hb : b.length < 2 ^ 64 := by
    simp only [encode, Option.filter_eq_some_iff, decide_eq_true_eq] at h; exact h.2.2
  have hd : decode κ K wd (l, b) = some y := by
    have e : ∃ x, encode κ K wd x = some (l, b) := ⟨y, h⟩
    rw [decode, dif_pos e]; exact congrArg some (oneToOne e.choose_spec h)
  exact ⟨gp (l, ⟨b, hb⟩), by rw [Table.at, dif_pos hb]; simp only [glued, hd]⟩
theorem encode_of {y : In p (primitives p κ K)} {x} (h : raw κ K wd y = some x) (f : Fits κ K y) (l : x.2.length < 2 ^ 64) :
    encode κ K wd y = some x := by
  rw [encode, h, Option.filter_eq_some_iff]; exact ⟨rfl, decide_eq_true ⟨f, l⟩⟩
variable (κ gt gp) in
abbrev seen : Oracles := Party.oracles κ (glued κ wd gt gp)
section Values
theorem seen_digest {x : Node p (primitives p κ K)} {k b} (h : raw κ K wd (.hash x) = some (.digest, byte k :: b)) (f : Fits κ K (In.hash x))
    (l : b.length + 1 < 2 ^ 64) : (seen κ gt gp).digest k b = digestBytes (gt (.hash x)) := by
  obtain ⟨r, e⟩ := at_encode (gt := gt) (gp := gp) (encode_of h f l)
  exact congrArg List.ofFn e
theorem seen_view {x : Node p (primitives p κ K)} {V k b} (h : raw κ K wd (.hash x) = some (.view, V ++ byte k :: b)) (f : Fits κ K (In.hash x))
    (l : (V ++ byte k :: b).length < 2 ^ 64) : (seen κ gt gp).view V k b = digestBytes (gt (.hash x)) := by
  obtain ⟨r, e⟩ := at_encode (gt := gt) (gp := gp) (encode_of h f l)
  exact congrArg List.ofFn e
theorem seen_challenge (d : Digest) : (seen κ gt gp).challenge (digestBytes d) = gt (.coin d) := by
  obtain ⟨r, e⟩ := at_encode (gt := gt) (gp := gp) (encode_of (y := .coin d) rfl trivial (by simp))
  funext j
  have : j.val < 2 ^ 25 := j.isLt.trans (by norm_num)
  refine (congrArg (fun v : Fin (2 ^ 25) → Fq => nth v j.val) e).trans ?_
  exact (dif_pos this).trans (dif_pos j.isLt)
variable (k : Key) (sid : Digest) {i l : ℕ} (hi : i < 256) (hl : l < 256)
include hi hl
theorem seen_tagKey : (seen κ gt gp).tagKey (bytesOf k) (digestBytes sid) i l = bytesOf (gt (.tagKey k sid i l)) := by
  obtain ⟨r, e⟩ := at_encode (gt := gt) (gp := gp) (encode_of (y := .tagKey k sid i l) rfl ⟨hi, hl⟩ (by simp [pair, length_word]))
  exact (congrArg (fun v => (List.ofFn v).take 32) e).trans (half_lift _ _)
theorem seen_half : (seen κ gt gp).padHalf (bytesOf k) (digestBytes sid) i l = bytesOf (gt (.half k sid i l)) := by
  obtain ⟨r, e⟩ := at_encode (gt := gt) (gp := gp) (encode_of (y := .half k sid i l) rfl ⟨hi, hl⟩ (by simp [pair, length_word]))
  exact (congrArg (fun v => (List.ofFn v).take 32) e).trans (half_lift _ _)
theorem seen_tag (y : Digest) :
    (seen κ gt gp).tag (bytesOf k) (digestBytes sid) l i (digestBytes y) = bytesOf (gt (.tag k sid i l y)) := by
  obtain ⟨r, e⟩ := at_encode (gt := gt) (gp := gp) (encode_of (y := .tag k sid i l y) rfl ⟨hi, hl⟩ (by simp [pair, length_word]))
  exact (congrArg (fun v => (List.ofFn v).take 32) e).trans (half_lift _ _)
theorem seen_kappa : (seen κ gt gp).keyName (bytesOf k) (digestBytes sid) i l = digestBytes (gt (.kappa k sid i l)) := by
  obtain ⟨r, e⟩ := at_encode (gt := gt) (gp := gp) (encode_of (y := .kappa k sid i l) rfl ⟨hi, hl⟩ (by simp [pair, length_word]))
  exact congrArg List.ofFn e
theorem seen_mask (f : Bool) (y : Digest) {ct : Bytes} (hc : ct.length = kemBytes) :
    (seen κ gt gp).keyMask f (bytesOf k) (digestBytes sid) i l (digestBytes y) ct = bytesOf (gt (.mask f k ct sid i l y)) := by
  have len : (pair (bytesOf k) (digestBytes sid) i l ++ digestBytes y ++ ct).length < 2 ^ 64 := by simp [pair, length_word, hc, kemBytes]
  cases f
  · obtain ⟨r, e⟩ := at_encode (l := .keyMask) (gt := gt) (gp := gp) (encode_of (y := .mask false k ct sid i l y) rfl ⟨hc, hi, hl⟩ len)
    refine .trans ?_ ((congrArg (fun v : Fin 64 → Fin 256 => (List.ofFn v).take 32) e).trans (half_lift _ _))
    simp only [seen, Party.oracles, Bool.false_eq_true, if_false, pair]
  · obtain ⟨r, e⟩ := at_encode (l := .spareMask) (gt := gt) (gp := gp) (encode_of (y := .mask true k ct sid i l y) rfl ⟨hc, hi, hl⟩ len)
    refine .trans ?_ ((congrArg (fun v : Fin 64 → Fin 256 => (List.ofFn v).take 32) e).trans (half_lift _ _))
    simp only [seen, Party.oracles, if_true, pair]
theorem seen_points : (seen κ gt gp).points (bytesOf k) (digestBytes sid) i l = nth (gt (.stream k sid i l)) := by
  obtain ⟨r, e⟩ := at_encode (gt := gt) (gp := gp) (encode_of (y := .stream k sid i l) rfl ⟨hi, hl⟩ (by simp [pair, length_word]))
  exact congrArg nth e
theorem seen_pads (d : Digest) {b : ℕ} (hb : b + 1 < 2 ^ 32) :
    (seen κ gt gp).pads (bytesOf k) (digestBytes sid) i l (digestBytes d) (b + 1) = nth (gt (.pad k sid i l d b)) := by
  obtain ⟨r, e⟩ := at_encode (gt := gt) (gp := gp) (encode_of (y := .pad k sid i l d b) rfl ⟨hi, hl, hb⟩ (by simp [pair, length_word]))
  exact congrArg nth e
theorem seen_give (V : Digest) {ct : Bytes} (hc : ct.length = kemBytes) :
    (seen κ gt gp).givePad (bytesOf k) (digestBytes sid) i l (digestBytes V) ct = nth (gt (.give k ct sid V i l)) := by
  obtain ⟨r, e⟩ := at_encode (l := .give) (gt := gt) (gp := gp)
    (encode_of (y := .give k ct sid V i l) rfl ⟨hc, hi, hl⟩ (by simp [pair, length_word, hc, kemBytes]))
  exact congrArg nth e
end Values

/-! ## The real service with the coins of one move -/
variable (z : Ring p (primitives p κ K)) (R : Book p.N (primitives p κ K) → Bytes → Bytes)
/-- The answers of the service to calls that change nothing. -/
def look (b : Book p.N (primitives p κ K)) : (x : Service p.N (primitives p κ K)) → x.Reply
  | .verify i m s => if i ∈ p.C then ∃ k ∈ b.enrolled i, κ.verify k m s else κ.verify (z.id i).1 m s
  | .decaps l c => (primitives p κ K).opens (z.kem l).2 c
  | .link t a => (sender z.drawn z.seat t a).map fun s => (primitives p κ K).wrap (z.kem a).1 (z.coins s (z.kem a).1)
  | .wrap a ek => some ((primitives p κ K).wrap ek (z.coins a ek))
  | .key a => (z.kem a).1
  | .enrol .. => () | .sign .. => none
/-- The signature on `m` under the coins `R b m`. -/
def signWith (b : Book p.N (primitives p κ K)) (i : Party p) (m : Bytes) : Bytes := κ.sign (z.id i).2 m (R b m)
/-- The service, where the coins of a signature are a function of the log and the message. -/
def detSvc : (x : Service p.N (primitives p κ K)) → Book p.N (primitives p κ K) → PMF (x.Reply × Book p.N (primitives p κ K))
  | .sign i m, b => .pure (if i ∈ p.C then (none, b) else (some (signWith z R b i m), { b with signed := (i, m) :: b.signed }))
  | x, b => tabSvc z x b
variable (gt) in
abbrev lawC (c : Code p (primitives p κ K) α) (b : Book p.N (primitives p κ K)) := lawWith (fixedN gt (detSvc z R)) c b
variable (gt) in
/-- The value of calm typed code. -/
def evC (b : Book p.N (primitives p κ K)) : Code p (primitives p κ K) α → α
  | .ret a => a
  | .draw l k => evC b (k l.support_nonempty.some)
  | .ask (.inl x) k => evC b (k (look z b x))
  | .ask (.inr x) k => evC b (k (gt x))
variable {z R}
theorem det_reads {o} {x : Service p.N (primitives p κ K)} (h : reads o x) (b) : detSvc z R x b = .pure (look z b x, b) := by
  cases x <;> simp only [reads] at h
  · simp [detSvc, tabSvc, realSvc, Gyre.Records.service, Gyre.Records.serveWith, look, fixed, Prog.pure_eq]; rfl
  · rfl
  · have u : ∀ l c, Gyre.Records.uniformKey False z.toSeeds l c = none := fun l c => by simp [Gyre.Records.uniformKey]
    simp only [detSvc, tabSvc, realSvc, Gyre.Records.service, Gyre.Records.serveWith, look, u]
    rfl
theorem lawC_calm {o} {c : Code p (primitives p κ K) α} (h : Calm o c) (b) : lawC gt z R c b = .pure (evC gt z b c, b) := by
  induction c with
  | ret a => rfl
  | draw => exact False.elim h
  | ask x k ih =>
    rcases x with x | x
    · simp only [lawC, lawWith, fixedN, Gyre.Records.Typed.fixedly, det_reads h.1, PMF.pure_bind]; exact ih _ (h.2 _)
    · have : fixedN gt (detSvc z R) (.inr x) b = .pure (gt x, b) := by
        cases x <;> first | rfl | exact absurd rfl (h.1 _ _ _ _)
      simp only [lawC, lawWith, this, PMF.pure_bind]; exact ih _ (h.2 _)
theorem lawC_step {o} {c : Code p (primitives p κ K) β} (h : Calm o c) (f : β → Code p (primitives p κ K) α) (b) :
    lawC gt z R (c >>= f) b = lawC gt z R (f (evC gt z b c)) b := by rw [lawC, lawWith_seq, ← lawC, lawC_calm h, PMF.pure_bind]
theorem lawC_sign {i} (hi : i ∉ p.C) (m b) : lawC gt z R (Gyre.Records.Typed.use (.sign i m)) b =
    .pure (some (signWith z R b i m), { b with signed := (i, m) :: b.signed }) := by
  refine (lawWith_call _ _ _).trans ?_
  simp only [fixedN, Gyre.Records.Typed.fixedly, detSvc, hi, if_false]
variable (b : Book p.N (primitives p κ K))
@[simp] theorem evC_pure (a : α) : evC gt z b (pure a) = a := rfl
@[simp] theorem evC_bind (c : Code p (primitives p κ K) α) (f : α → Code p (primitives p κ K) β) : evC gt z b (c >>= f) = evC gt z b (f (evC gt z b c)) := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact ih _
  | ask x k ih => rcases x with x | x <;> exact ih _
@[simp] theorem evC_map (f : α → β) (c : Code p (primitives p κ K) α) : evC gt z b (f <$> c) = f (evC gt z b c) := evC_bind b c fun a => pure (f a)
@[simp] theorem evC_hash (x : Node p (primitives p κ K)) : evC gt z b (Gyre.Records.Typed.hash x) = gt (.hash x) := rfl
@[simp] theorem evC_each {n : ℕ} (f : Fin n → Code p (primitives p κ K) α) : evC gt z b (each n f) = fun i => evC gt z b (f i) := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih => rw [each_succ]; simp only [evC_bind, ih, evC_pure]; exact Fin.cons_self_tail fun i => evC gt z b (f i)
@[simp] theorem evC_mapM {γ : Type} (f : γ → Code p (primitives p κ K) α) (l : List γ) : evC gt z b (l.mapM f) = l.map fun a => evC gt z b (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons]; simp only [evC_bind, ih, evC_pure, List.map_cons]
/-! ## Code that leaves the book, with links among its calls -/
variable (gt z R) in
/-- The code has one value and leaves the book. -/
def Still (c : Code p (primitives p κ K) α) : Prop := ∀ b, lawC gt z R c b = .pure (evC gt z b c, b)
theorem Still.calm {o} {c : Code p (primitives p κ K) α} (h : Calm o c) : Still gt z R c := lawC_calm h
theorem Still.step {c : Code p (primitives p κ K) β} (h : Still gt z R c) (f : β → Code p (primitives p κ K) α) (b) :
    lawC gt z R (c >>= f) b = lawC gt z R (f (evC gt z b c)) b := by rw [lawC, lawWith_seq, ← lawC, h b, PMF.pure_bind]
theorem Still.pure (a : α) : Still gt z R (pure a) := fun _ => rfl
theorem Still.bind {c : Code p (primitives p κ K) β} {f : β → Code p (primitives p κ K) α} (h : Still gt z R c) (hf : ∀ a, Still gt z R (f a)) :
    Still gt z R (c >>= f) := fun b => by rw [h.step, hf _ b, evC_bind]
theorem Still.map {c : Code p (primitives p κ K) β} (f : β → α) (h : Still gt z R c) : Still gt z R (f <$> c) := h.bind fun _ => .pure _
theorem Still.each {n : ℕ} {f : Fin n → Code p (primitives p κ K) α} (h : ∀ i, Still gt z R (f i)) : Still gt z R (each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => rw [each_succ]; exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _
theorem Still.linkTo (σ a i u c ek) : Still gt z R (Gyre.Records.Typed.linkTo σ a i u c ek) := fun b => by
  unfold Gyre.Records.Typed.linkTo Gyre.Records.Typed.linkAt
  cases Gyre.Records.seatOf _ c i <;> split <;> first | exact lawWith_call _ _ _ | rfl
end Gyre.Party.Many
