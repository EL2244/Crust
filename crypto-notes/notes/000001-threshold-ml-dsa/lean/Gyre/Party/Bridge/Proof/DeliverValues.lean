import Gyre.Party.Bridge.Proof.Tables
import Gyre.Party.Bridge.Proof.Codec
import Gyre.Keyed.Proof.TypedEval
/-! # The oracles on bytes read the typed table, and calm typed code has a value -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Node Code Calm reads)
variable {p : Setup} {κ : Fixed} {α β : Type} {gt : (x : In p (prims κ)) → x.Out} {gp : Table}

theorem at_encode (hN : p.N < 256) {y : In p (prims κ)} {l b} (h : encode κ wd y = some (l, b)) :
    ∃ r, (glued κ wd gt gp).at l b = lift κ y l (gt y) r := by
  have hb : b.length < 2 ^ 64 := by
    simp only [encode, Option.filter_eq_some_iff, decide_eq_true_eq] at h; exact h.2.2
  have hd : decode κ wd (l, b) = some y := by
    have e : ∃ x, encode κ wd x = some (l, b) := ⟨y, h⟩
    rw [decode, dif_pos e]; exact congrArg some (oneToOne p κ wd _ _ _ hN e.choose_spec h)
  exact ⟨gp (l, ⟨b, hb⟩), by rw [Table.at, dif_pos hb]; simp only [glued, hd]⟩
theorem encode_of {y : In p (prims κ)} {x} (h : raw κ wd y = some x) (f : Fits κ y) (l : x.2.length < 2 ^ 64) :
    encode κ wd y = some x := by
  rw [encode, h, Option.filter_eq_some_iff]; exact ⟨rfl, decide_eq_true ⟨f, l⟩⟩
theorem half_lift (v : Key) (r : Fin 64 → Fin 256) :
    (List.ofFn fun i : Fin 64 => if i.val < 32 then (bytesOf v).getD i.val 0 else r i).take 32 = bytesOf v :=
  List.ext_getElem (by simp) fun i h h' => by
    have : i < 32 := by simpa using h'
    rw [List.getElem_take, List.getElem_ofFn, if_pos this, List.getD_eq_getElem _ _ h']
theorem length_word (n : ℕ) : (word n).length = 4 := by simp [word]
variable (κ gt gp) in
abbrev seen : Oracles := Party.oracles κ (glued κ wd gt gp)
section Values
variable (hN : p.N < 256)
include hN
theorem seen_digest {x : Node p (prims κ)} {k b} (h : raw κ wd (.hash x) = some (.digest, byte k :: b)) (f : Fits κ (In.hash x))
    (l : b.length + 1 < 2 ^ 64) : (seen κ gt gp).digest k b = digestBytes (gt (.hash x)) := by
  obtain ⟨r, e⟩ := at_encode (gt := gt) (gp := gp) hN (encode_of h f l)
  exact congrArg List.ofFn e
theorem seen_view {x : Node p (prims κ)} {V k b} (h : raw κ wd (.hash x) = some (.view, V ++ byte k :: b)) (f : Fits κ (In.hash x))
    (l : (V ++ byte k :: b).length < 2 ^ 64) : (seen κ gt gp).view V k b = digestBytes (gt (.hash x)) := by
  obtain ⟨r, e⟩ := at_encode (gt := gt) (gp := gp) hN (encode_of h f l)
  exact congrArg List.ofFn e
variable (k : Key) (sid : Digest) (i l : Party p)
theorem seen_tagKey : (seen κ gt gp).tagKey (bytesOf k) (digestBytes sid) (num i) (num l) = bytesOf (gt (.tagKey k sid i l)) := by
  obtain ⟨r, e⟩ := at_encode (gt := gt) (gp := gp) hN (encode_of (y := .tagKey k sid i l) rfl trivial (by simp [pair, length_word]))
  exact (congrArg (fun v => (List.ofFn v).take 32) e).trans (half_lift _ _)
theorem seen_half : (seen κ gt gp).padHalf (bytesOf k) (digestBytes sid) (num i) (num l) = bytesOf (gt (.half k sid i l)) := by
  obtain ⟨r, e⟩ := at_encode (gt := gt) (gp := gp) hN (encode_of (y := .half k sid i l) rfl trivial (by simp [pair, length_word]))
  exact (congrArg (fun v => (List.ofFn v).take 32) e).trans (half_lift _ _)
theorem seen_tag (y : Digest) :
    (seen κ gt gp).tag (bytesOf k) (digestBytes sid) (num l) (num i) (digestBytes y) = bytesOf (gt (.tag k sid i l y)) := by
  obtain ⟨r, e⟩ := at_encode (gt := gt) (gp := gp) hN (encode_of (y := .tag k sid i l y) rfl trivial (by simp [pair, length_word]))
  exact (congrArg (fun v => (List.ofFn v).take 32) e).trans (half_lift _ _)
theorem seen_kappa : (seen κ gt gp).keyName (bytesOf k) (digestBytes sid) (num i) (num l) = digestBytes (gt (.kappa k sid i l)) := by
  obtain ⟨r, e⟩ := at_encode (gt := gt) (gp := gp) hN (encode_of (y := .kappa k sid i l) rfl trivial (by simp [pair, length_word]))
  exact congrArg List.ofFn e
theorem seen_mask (f : Bool) (y : Digest) {ct : Bytes} (hc : ct.length = kemBytes) :
    (seen κ gt gp).keyMask f (bytesOf k) (digestBytes sid) (num i) (num l) (digestBytes y) ct = bytesOf (gt (.mask f k ct sid i l y)) := by
  have len : (pair (bytesOf k) (digestBytes sid) i l ++ digestBytes y ++ ct).length < 2 ^ 64 := by simp [pair, length_word, hc, kemBytes]
  cases f
  · obtain ⟨r, e⟩ := at_encode (l := .keyMask) (gt := gt) (gp := gp) hN (encode_of (y := .mask false k ct sid i l y) rfl hc len)
    refine .trans ?_ ((congrArg (fun v : Fin 64 → Fin 256 => (List.ofFn v).take 32) e).trans (half_lift _ _))
    simp only [seen, Party.oracles, Bool.false_eq_true, if_false, pair]
  · obtain ⟨r, e⟩ := at_encode (l := .spareMask) (gt := gt) (gp := gp) hN (encode_of (y := .mask true k ct sid i l y) rfl hc len)
    refine .trans ?_ ((congrArg (fun v : Fin 64 → Fin 256 => (List.ofFn v).take 32) e).trans (half_lift _ _))
    simp only [seen, Party.oracles, if_true, pair]
theorem seen_points : (seen κ gt gp).points (bytesOf k) (digestBytes sid) (num i) (num l) = nth (gt (.stream k sid i l)) := by
  obtain ⟨r, e⟩ := at_encode (gt := gt) (gp := gp) hN (encode_of (y := .stream k sid i l) rfl trivial (by simp [pair, length_word]))
  exact congrArg nth e
theorem seen_pads (d : Digest) {b : ℕ} (hb : b + 1 < 2 ^ 32) :
    (seen κ gt gp).pads (bytesOf k) (digestBytes sid) (num i) (num l) (digestBytes d) (b + 1) = nth (gt (.pad k sid i l d b)) := by
  obtain ⟨r, e⟩ := at_encode (gt := gt) (gp := gp) hN (encode_of (y := .pad k sid i l d b) rfl hb (by simp [pair, length_word]))
  exact congrArg nth e
theorem seen_challenge (d : Digest) : (seen κ gt gp).challenge (digestBytes d) = gt (.coin d) := by
  obtain ⟨r, e⟩ := at_encode (gt := gt) (gp := gp) hN (encode_of (y := .coin d) rfl trivial (by simp))
  funext j
  have : j.val < 2 ^ 25 := j.isLt.trans (by norm_num)
  refine (congrArg (fun v : Fin (2 ^ 25) → Fq => nth v j.val) e).trans ?_
  exact (dif_pos this).trans (dif_pos j.isLt)
end Values

/-! ## The real service with the coins of one move -/
variable (z : Seeds p.N (prims κ)) (R : Book p.N (prims κ) → Bytes → Bytes)
/-- The answers of the real service to calls that change nothing. -/
def look (b : Book p.N (prims κ)) : (x : Service p.N (prims κ)) → x.Reply
  | .verify i m s => if i ∈ p.C then ∃ k ∈ b.enrolled i, κ.verify k.1 m s else κ.verify (z.id i).1 m s
  | .decaps l c => if l ∈ p.C then 0 else (prims κ).opens (z.kem l).2 c
  | .link i l => if i ∈ p.C then none else if l ∉ p.C then some (z.link i l) else (b.links l).map (· i)
  | .enrol .. => () | .sign .. => none
/-- The signature on `m` under the coins `R b m`. -/
def signWith (b : Book p.N (prims κ)) (i : Party p) (m : Bytes) : Bytes := κ.sign (z.id i).2 m (R b m)
/-- The real service, where the coins of a signature are a function of the log and the message. -/
def detSvc : (x : Service p.N (prims κ)) → Book p.N (prims κ) → PMF (x.Reply × Book p.N (prims κ))
  | .sign i m, b => .pure (if i ∈ p.C then (none, b) else (some (signWith z R b i m), { b with signed := (i, m) :: b.signed }))
  | x, b => realSvc z x b
variable (gt) in
abbrev lawC (c : Code p (prims κ) α) (b : Book p.N (prims κ)) := lawWith (fixedN gt (detSvc z R)) c b
variable (gt) in
/-- The value of calm typed code. -/
def evC (b : Book p.N (prims κ)) : Code p (prims κ) α → α
  | .ret a => a
  | .draw l k => evC b (k l.support_nonempty.some)
  | .ask (.inl x) k => evC b (k (look z b x))
  | .ask (.inr x) k => evC b (k (gt x))
variable {z R}
theorem det_reads {o} {x : Service p.N (prims κ)} (h : reads o x) (b) : detSvc z R x b = .pure (look z b x, b) := by
  cases x <;> simp only [reads] at h
  · simp [detSvc, realSvc, Gyre.Keyed.service, Gyre.Keyed.serveWith, look, fixed, Prog.pure_eq]; rfl
  all_goals
    have u : ∀ l c, Gyre.Keyed.uniformKey p.C False z l c = none := fun l c => by simp [Gyre.Keyed.uniformKey]
    simp only [detSvc, realSvc, Gyre.Keyed.service, Gyre.Keyed.serveWith, look, u]
    split_ifs <;> rfl
theorem lawC_calm {o} {c : Code p (prims κ) α} (h : Calm o c) (b) : lawC gt z R c b = .pure (evC gt z b c, b) := by
  induction c with
  | ret a => rfl
  | draw => exact False.elim h
  | ask x k ih =>
    rcases x with x | x
    · simp only [lawC, lawWith, fixedN, Gyre.Keyed.Typed.fixedly, det_reads h.1, PMF.pure_bind]; exact ih _ (h.2 _)
    · have : fixedN gt (detSvc z R) (.inr x) b = .pure (gt x, b) := by
        cases x <;> first | rfl | exact absurd rfl (h.1 _ _ _ _)
      simp only [lawC, lawWith, this, PMF.pure_bind]; exact ih _ (h.2 _)
theorem lawC_step {o} {c : Code p (prims κ) β} (h : Calm o c) (f : β → Code p (prims κ) α) (b) :
    lawC gt z R (c >>= f) b = lawC gt z R (f (evC gt z b c)) b := by rw [lawC, lawWith_seq, ← lawC, lawC_calm h, PMF.pure_bind]
theorem lawC_sign {i} (hi : i ∉ p.C) (m b) : lawC gt z R (Gyre.Keyed.Typed.use (.sign i m)) b =
    .pure (some (signWith z R b i m), { b with signed := (i, m) :: b.signed }) := by
  refine (lawWith_call _ _ _).trans ?_
  simp only [fixedN, Gyre.Keyed.Typed.fixedly, detSvc, hi, if_false]
variable (b : Book p.N (prims κ))
@[simp] theorem evC_pure (a : α) : evC gt z b (pure a) = a := rfl
@[simp] theorem evC_bind (c : Code p (prims κ) α) (f : α → Code p (prims κ) β) : evC gt z b (c >>= f) = evC gt z b (f (evC gt z b c)) := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact ih _
  | ask x k ih => rcases x with x | x <;> exact ih _
@[simp] theorem evC_map (f : α → β) (c : Code p (prims κ) α) : evC gt z b (f <$> c) = f (evC gt z b c) := evC_bind b c fun a => pure (f a)
theorem evC_ask (x : In p (prims κ)) : evC gt z b (Gyre.Keyed.Typed.ask x) = gt x := rfl
@[simp] theorem evC_hash (x : Node p (prims κ)) : evC gt z b (Gyre.Keyed.Typed.hash x) = gt (.hash x) := rfl
@[simp] theorem evC_each {n : ℕ} (f : Fin n → Code p (prims κ) α) : evC gt z b (each n f) = fun i => evC gt z b (f i) := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih => rw [each_succ]; simp only [evC_bind, ih, evC_pure]; exact Fin.cons_self_tail fun i => evC gt z b (f i)
@[simp] theorem evC_mapM {γ : Type} (f : γ → Code p (prims κ) α) (l : List γ) : evC gt z b (l.mapM f) = l.map fun a => evC gt z b (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons]; simp only [evC_bind, ih, evC_pure, List.map_cons]
end Gyre.Party.Bridge
