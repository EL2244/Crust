import Common.Hops.Proof.LawVia
import MoulinMajority.Proof.LinkPlan
open Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Name
open Classical Function Shared.Games Moulin.Proof Common
open Shared.Gauss hiding Dig
open Moulin.Engine (nth)
variable {G : Setup} (k : Kit G) (L : ℕ) (t : HiddenStore G)

abbrev νR := laws Cell.law Names.law
def Mutual (a : ℕ) (b : ℕ ⊕ Bytes) (x y : List Bytes) : Prop := ∃ c, b = .inl c ∧ ((c, encode y), .inl a, encode x) ∈ t.edges
def joined (a : ℕ) (b : ℕ ⊕ Bytes) (x y : List Bytes) : HiddenStore G := if Mutual t a b x y then { t with pairs := t.pairs ++ [b] }
  else { t with pairs := t.pairs ++ [.inl a], edges := t.edges ++ [((a, encode x), b, encode y)] }
def classOf (c : ℕ) (y : List Bytes) : ℕ := (t.made.lookup (c, encode y)).getD t.names.length
def ran (c : ℕ) (y : List Bytes) : HiddenStore G :=
  { t with names := t.names ++ [.inl (classOf t c y)], made := t.made ++ [((c, encode y), classOf t c y)] }
variable {t}
theorem right_ask (h : t.disclosed = []) (f) : level k L t (.ask f) = (·, t) <$> pub f := by
  refine (Hop.via_map ..).trans (congrArg _ ?_)
  cases f <;> first | rfl | (unfold HiddenStore.ask; simp only [h, List.find?_nil]; rfl)
variable (t)
theorem right_hedge (y n) : level k L t (.hedge y n) = pure ((), t) := rfl
theorem right_nonce : level k L t .nonce = (·, t) <$> fresh 64 := rfl
theorem right_seed : level k L t .seed = pure (t.names.length, { t with names := t.names ++ [.inl t.names.length] }) := rfl
theorem right_enc_key (key) : level k L t (.enc (.inr key)) = (fun m : Coins => let y := k.K.enc key m
    (some (y.1, t.kems.length), { t with kems := t.kems ++ [.inr (List.ofFn y.2)] })) <$> sample (unif Coins) := rfl
theorem right_enc_host (h) : level k L t (.enc (.inl h)) = if t.cts.length < k.m ∧ k.host h = h then
    (fun m : Coins => let y := (k.K.enc (k.K.gen (t.seeds h)).1 m).1
      (some (y, t.kems.length), { t with kems := t.kems ++ [.inl t.cts.length], cts := t.cts ++ [(h, y)] })) <$> sample (unif Coins)
    else pure (none, t) := by
  show cells (ite _ _ _) = _
  split_ifs <;> rfl
variable {L} in
theorem right_wide (l : L < 6) : level k L t .wideMask =
    fresh 64 >>= fun key => (wideOf ·, t) <$> each 4 fun j => pub (.g (label "draw") (encode [key, text "wide", le 2 j])) := if_pos l
variable {t}
theorem right_pair_raw {n a} (e : t.kems.getD n (.inr []) = .inr a) (h ct x y) : level k L t (.pair h ct n x y) =
    kemAt L (.inr a) (encode x) >>= fun u => (fun v => (t.pairs.length, { t with pairs := t.pairs ++ [.inr (xor64 u v)] })) <$>
      kemAt L (t.dec k h ct) (encode y) := by
  unfold level; simp only [e]; rfl
theorem right_pair {n a} (e : t.kems.getD n (.inr []) = .inl a) (h ct x y) : level k L t (.pair h ct n x y) =
    pure (t.pairs.length, joined t a (t.dec k h ct) x y) := by
  unfold level HiddenStore.answer; simp only [e]; rfl
theorem right_run_raw {n b} (e : t.pairs.getD n (.inr []) = .inr b) (y) : level k L t (.run n y) =
    (fun u => (t.names.length, { t with names := t.names ++ [.inr (u.read 0 64)] })) <$> pub (.prf b (label "run") (encode y)) := by
  unfold level HiddenStore.answer; simp only [e]; rfl
theorem right_run {n c} (e : t.pairs.getD n (.inr []) = .inl c) (y) : level k L t (.run n y) = pure (t.names.length, ran t c y) := by
  unfold level HiddenStore.answer; simp only [e]; rfl
theorem note_bad {g : Log} (u : g.bad = true) (x : SecretCall G) (r : x.Reply) : (g.note k t x r).bad = true := by
  have o (b y) : (g.open t b y).bad = true := by cases b <;> simp [Log.open, u]
  cases x <;> try exact u
  · unfold Log.note; dsimp only; split
    · exact o ..
    · split_ifs <;> simp [u]
  · exact o ..
theorem won (x : SecretCall G) (σ : HiddenStore G × Log) (u : σ.2.bad = true) : Leaves (fun r => r.2.2.bad = true) (noted k (level k L) x σ) :=
  leaves_map _ fun r => note_bad k u x r.1
theorem pairKey_edge {c : ℕ} (m : c ∈ t.edges.map (·.1.1)) (e) (p) :
    pairKey L { t with pairs := p, edges := t.edges ++ [e] } c = pairKey L t c := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 m
  unfold pairKey
  rw [List.find?_append, Option.or_of_isSome (List.find?_isSome.2 ⟨z, hz, by simp⟩)]
theorem nameOf_edge (m : ∀ x ∈ t.made, x.1.1 ∈ t.edges.map (·.1.1)) (e) (p) (c : ℕ) :
    nameOf L { t with pairs := p, edges := t.edges ++ [e] } c = nameOf L t c := by
  unfold nameOf
  cases h : t.made.find? (·.2 = c) with
  | none => rfl
  | some x => simp only [Option.elim, pairAt, Sum.elim_inl, pairKey_edge L (m x (List.mem_of_find?_eq_some h))]
theorem classOf_cases (c : ℕ) (y : List Bytes) : ((c, encode y), classOf t c y) ∈ t.made ∨
    classOf t c y = t.names.length ∧ ∀ x ∈ t.made, x.1 ≠ (c, encode y) := by
  unfold classOf
  cases h : t.made.lookup (c, encode y) with
  | some e => obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 h; exact .inl (by simp [e'])
  | none => exact .inr ⟨rfl, fun x m e => by simpa [e] using List.lookup_eq_none_iff.1 h x m⟩
theorem nameOf_ran {c e : ℕ} (y : List Bytes) (l : e < t.names.length) : nameOf L (ran t c y) e = nameOf L t e := by
  unfold nameOf
  have : (ran t c y).made.find? (·.2 = e) = t.made.find? (·.2 = e) := by
    show (t.made ++ _).find? _ = _
    rw [List.find?_append]
    cases h : t.made.find? (·.2 = e) with
    | some x => rfl
    | none =>
      have n : classOf t c y ≠ e := (classOf_cases c y).elim (fun m => by simpa using List.find?_eq_none.1 h _ m) fun m => by omega
      simp [n]
  rw [this]; rfl
theorem nameOf_new {c : ℕ} (y : List Bytes) (one : ∀ x ∈ t.made, x.2 < t.names.length ∧ ∀ x' ∈ t.made, x.2 = x'.2 → x.1 = x'.1) :
    nameOf L (ran t c y) (classOf t c y) = (·.read 0 64) <$> pairAt L t (.inl c) "run" (encode y) := by
  unfold nameOf
  obtain ⟨x, h⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2
    ⟨((c, encode y), classOf t c y), by simp [ran], by simp⟩ : ((ran t c y).made.find? (·.2 = classOf t c y)).isSome)
  have e : x.2 = classOf t c y := by simpa using List.find?_some h
  have : x.1 = (c, encode y) := by
    rcases List.mem_append.1 (List.mem_of_find?_eq_some h) with m | m
    · rcases classOf_cases (t := t) c y with m' | m'
      · exact (one x m).2 _ m' e
      · have := (one x m).1; omega
    · rw [List.mem_singleton.1 m]
  rw [h]; simp only [Option.elim, this]; rfl
theorem noDraw_kemAt (e y) : NoDraw (kemAt L e y) := by
  cases e
  · simp only [kemAt, Sum.elim_inl]; split_ifs; exacts [fun _ _ => trivial, fun _ => trivial]
  · exact fun _ => trivial
theorem noDraw_pairKey (c) : NoDraw (pairKey L t c) := by
  unfold pairKey; split_ifs
  · cases t.edges.find? (·.1.1 = c)
    exacts [trivial, noDraw_bind (noDraw_kemAt ..) fun _ => noDraw_bind (noDraw_kemAt ..) fun _ => trivial]
  · exact fun _ => trivial
theorem noDraw_pairAt (e w y) : NoDraw (pairAt L t e w y) := by
  cases e
  · simp only [pairAt, Sum.elim_inl]; split_ifs; exacts [noDraw_bind (noDraw_pairKey L _) fun _ _ => trivial, fun _ => trivial]
  · exact fun _ => trivial
theorem getD_rel {α γ : Type} {Rl : α → γ → Prop} {l : List α} {l' : List γ} (h : List.Forall₂ Rl l l') {a c} (d : Rl a c) (n : ℕ) :
    Rl (l.getD n a) (l'.getD n c) := by
  induction h generalizing n with
  | nil => exact d
  | cons u _ ih => cases n; exacts [u, ih _]
theorem xor64_comm (u v : Stream) : xor64 u v = xor64 v u := List.map_congr_left fun _ _ => Fin.ext (congrArg (· % 256) (Nat.xor_comm ..))
end MoulinMajority.Linking.Name
