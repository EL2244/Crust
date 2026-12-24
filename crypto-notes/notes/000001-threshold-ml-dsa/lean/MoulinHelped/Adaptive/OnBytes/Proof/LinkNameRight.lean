import Common.Hops.Proof.LawVia
import MoulinHelped.Proof.ByteApart
import MoulinHelped.Proof.LinkNameBase
import MoulinHelped.Adaptive.OnBytes.Proof.LinkNameLeft
/-! # Level 2, call by call -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Name
open Classical Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Name
open Shared.Gauss hiding Dig
open Moulin.Engine (nth)
variable {G : Setup} (k : Kit G) (t : HiddenStore G)

abbrev νR := laws Cell.law Names.law
abbrev Edge := (ℕ × Bytes) × (ℕ ⊕ Bytes) × Bytes
def readR : PairPoint → Lv Stream
  | (.inl key, y) => pub (.prf key (label "pair") y) | (.inr n, y) => own (0, n, label "pair", y)
/-- The bytes of a pair key at level 2, from the shown keys, the edges and the halves. -/
def pk (sp : List (ℕ × Bytes)) (ed : List Edge) (hv : List (ℕ × Bytes)) (c : ℕ) : Lv Bytes := (sp.lookup c).elim ((ed.find? (·.1.1 = c)).elim (pure []) fun e =>
  (fun u => xorBytes (u.read 0 64) ((hv.lookup c).getD [])) <$> own (0, c, label "pair", e.1.2)) pure
def nm (key : ℕ → Lv Bytes) (md : List ((ℕ × Bytes) × ℕ)) (c : ℕ) : Lv Bytes := (md.find? (·.2 = c)).elim (bytesOf (.name c)) fun x =>
  (fun u : Stream => u.read 0 64) <$> (key x.1.1 >>= fun b => pub (.prf b (label "run") x.1.2))
abbrev keyOf : ℕ → Lv Bytes := pk t.shownPairs t.edges t.halves
theorem pairKey_two (c) : pairKey 2 t c = keyOf t c := rfl
theorem nameOf_two (c) : nameOf 2 t c = nm (keyOf t) t.made c := rfl
theorem label_ne {a b : String} (ha : a ∈ labels) (hb : b ∈ labels) (ne : a ≠ b) : label a ≠ label b :=
  fun e => ne (List.inj_on_of_nodup_map Byte.labels_apart ha hb e)
theorem pairAt_inl (c w y) : pairAt 2 t (.inl c) w y = keyOf t c >>= fun b => pub (.prf b (label w) y) := rfl
theorem pairAt_inr (b) {w} (ne : label w ≠ label "pair") (y) : pairAt 2 t (.inr b) w y = pub (.prf b (label w) y) := if_pos ⟨by decide, ne⟩

def add (l : List (Source G)) (x : ℕ ⊕ Bytes) : List (Source G) := l.modify (l.length - 1) fun y => { y with items := y.items ++ [x] }
def roomed (hedge : Bytes × ℕ) (owner : Option (Party G)) (pos : ℕ) (l : List (Source G)) (n : ℕ) : (Bytes × ℕ) × ℕ × List (Source G) :=
  if 2 ^ 25 < pos + n then ((hedge.1, hedge.2 + 1), 0, l ++ [⟨owner, hedge, none, []⟩]) else (hedge, pos, l)
theorem note_eq (n x) : t.note n x = let r := roomed t.hedge t.owner t.pos t.sources n
    { t with hedge := r.1, pos := r.2.1 + n, sources := add r.2.2 x } := by
  unfold HiddenStore.note roomed; dsimp only; split_ifs <;> rfl
theorem notedL_eq (s : Safe G) (n x) : notedL s n x = let r := roomed s.hedge s.owner s.pos s.sources n
    { s with hedge := r.1, pos := r.2.1 + n, sources := add r.2.2 x } := by
  unfold notedL roomed; dsimp only; split_ifs <;> rfl

abbrev Mutual (a : ℕ) (b : ℕ ⊕ Bytes) (x y : List Bytes) : Prop := ∃ c, b = .inl c ∧ c ∉ t.shownKems ∧ ((c, encode y), .inl a, encode x) ∈ t.edges
def classOf (c : ℕ) (y : List Bytes) : ℕ := (t.made.lookup (c, encode y)).getD t.names.length
def ran (n c : ℕ) (y : List Bytes) : HiddenStore G := { t with
  names := t.names ++ [.inl (classOf t c y)], made := t.made ++ [((c, encode y), classOf t c y)], namesOf := t.namesOf ++ [t.pairsOf.getD n none] }
theorem right_hedge (y n) : level k 2 t (.hedge y n) = pure ((), { t with hedge := (y, n) }) := rfl
theorem right_source (h) : level k 2 t (.source h) = pure ((), HiddenStore.source { t with owner := some h }) := rfl
theorem right_nonce : level k 2 t .nonce = (fun x => (x, t.note 64 (.inr x))) <$> fresh 64 := rfl
theorem right_seed : level k 2 t .seed = pure (t.names.length, HiddenStore.note
    { t with names := t.names ++ [.inl t.names.length], namesOf := t.namesOf ++ [t.owner] } 64 (.inl t.names.length)) := rfl
theorem right_enc_key (key) : level k 2 t (.enc (.inr key)) = (fun m : Cn => let y := k.K.enc key m
    (some (y.1, t.kems.length), HiddenStore.note { t with kems := t.kems ++ [.inr (List.ofFn y.2)] } 32 (.inr (List.ofFn m)))) <$> sample (unif Cn) := rfl
variable {t}
theorem right_enc_none (h) (e : t.owner = none) : level k 2 t (.enc (.inl h)) = pure (none, t) := by
  show cells (t.owner.elim _ _) = _
  rw [e]; rfl
theorem right_enc_host (h) {g} (e : t.owner = some g) : level k 2 t (.enc (.inl h)) = (fun m : Cn => let y := k.K.enc (k.K.gen (t.seeds h)).1 m
    if t.May k g h then (some (y.1, t.kems.length), HiddenStore.note { t with
      kems := t.kems ++ [.inl t.cts.length], cts := t.cts ++ [(h, y.1)], caps := t.caps ++ [(g, List.ofFn y.2)] } 32 (.inr (List.ofFn m)))
    else (none, t.note 32 (.inr (List.ofFn m)))) <$> sample (unif Cn) := by
  show cells (t.owner.elim _ _) = _
  rw [e]
  refine congrArg (Prog.draw (unif Cn)) (funext fun m => ?_)
  show Prog.ret _ = Prog.ret _
  dsimp only; split_ifs <;> rfl
theorem cells_map {β γ : Type} (f : β → γ) (p : Sh β) : cells (f <$> p) = f <$> cells p := Hop.via_map ..
theorem cells_bind {β γ : Type} (p : Sh β) (f : β → Sh γ) : cells (p >>= f) = cells p >>= fun b => cells (f b) := Hop.via_bind ..
theorem right_pair_raw {n} (e : t.hiddenKem n = none) (h ct x y) : level k 2 t (.pair h ct n x y) =
    cells (t.kemAt (t.kems.getD n (.inr [])) x) >>= fun u => (fun v => (t.pairs.length,
      { t with pairsOf := t.pairsOf ++ [some h], pairs := t.pairs ++ [.inr (xor64 u v)] })) <$> cells (t.kemAt (t.dec k h ct) y) := by
  show cells (t.answer k (.pair h ct n x y)) = _
  unfold HiddenStore.answer; dsimp only
  rw [show HiddenStore.hiddenKem { t with pairsOf := t.pairsOf ++ [some h] } n = none from e]
  simp only [cells_map, cells_bind]
  refine (Law.bind_assoc ..).trans (congrArg _ (funext fun u => (Law.bind_assoc ..).trans rfl))
theorem right_pair_mutual {n a} (e : t.hiddenKem n = some a) {h ct x y} (m : Mutual t a (t.dec k h ct) x y) : level k 2 t (.pair h ct n x y) =
    pure (t.pairs.length, { t with pairsOf := t.pairsOf ++ [some h], pairs := t.pairs ++ [t.dec k h ct] }) := by
  show cells (t.answer k (.pair h ct n x y)) = _
  unfold HiddenStore.answer; dsimp only
  rw [show HiddenStore.hiddenKem { t with pairsOf := t.pairsOf ++ [some h] } n = some a from e]
  dsimp only; rw [if_pos m]; rfl
theorem right_pair_new {n a} (e : t.hiddenKem n = some a) {h ct x y} (m : ¬ Mutual t a (t.dec k h ct) x y) : level k 2 t (.pair h ct n x y) =
    (fun v => (t.pairs.length, { t with
      pairsOf := t.pairsOf ++ [some h], pairs := t.pairs ++ [.inl a], edges := t.edges ++ [((a, encode x), t.dec k h ct, encode y)]
      halves := t.halves ++ [(a, v.read 0 64)] })) <$> cells (t.kemAt (t.dec k h ct) y) := by
  show cells (t.answer k (.pair h ct n x y)) = _
  unfold HiddenStore.answer; dsimp only
  rw [show HiddenStore.hiddenKem { t with pairsOf := t.pairsOf ++ [some h] } n = some a from e]
  dsimp only; rw [if_neg m, cells_map, cells_map, Functor.map_map]; rfl
theorem right_outside (h ct y) : level k 2 t (.outside h ct y) = (·.read 0 64, t) <$> cells (t.kemAt (t.dec k h ct) y) := cells_map ..
theorem right_run {n c} (e : t.pairs.getD n (.inr []) = .inl c) (hid : c ∉ t.shownPairs.map (·.1)) (y) :
    level k 2 t (.run n y) = pure (t.names.length, ran t n c y) := by
  unfold level; dsimp only; rw [if_pos ⟨c, e, hid⟩]; unfold HiddenStore.answer; simp only [e, if_neg hid]; rfl
theorem right_run_raw {n} (e : ¬ ∃ c, t.pairs.getD n (.inr []) = .inl c ∧ c ∉ t.shownPairs.map (·.1)) (y) : level k 2 t (.run n y) =
    (fun u => (t.names.length, { t with names := t.names ++ [.inr (u.read 0 64)], namesOf := t.namesOf ++ [t.pairsOf.getD n none] })) <$>
      pairAt 2 t (t.pairs.getD n (.inr [])) "run" (encode y) := if_neg e
theorem open_bad {g : Log} (u : g.bad = true) (b y) : (g.open t b y).bad = true := by
  unfold Log.open; cases b.getLeft?.filter (· ∉ t.shownKems) <;> simp [u]
theorem open_tried (g : Log) (b y) : (g.open t b y).tried = g.tried := by
  unfold Log.open; cases b.getLeft?.filter (· ∉ t.shownKems) <;> rfl
theorem note_bad {g : Log} (u : g.bad = true) (x : SecretCall G) (r : x.Reply) : (g.note k t x r).bad = true := by
  cases x <;> try exact u
  · unfold Log.note Log.try; dsimp only; split
    · exact open_bad u ..
    · split_ifs <;> simp [u, open_bad u]
  · exact open_bad u ..
theorem pair_tried (g : Log) (h ct n x y r) : (g.note k t (.pair h ct n x y) r).tried =
    if (t.dec k h ct).isRight then g.tried ++ [(h.val, ct)] else g.tried := by
  unfold Log.note Log.try; dsimp only
  cases t.hiddenKem n with
  | none => dsimp only; rw [open_tried]
  | some a =>
    dsimp only
    by_cases m : Mutual t a (t.dec k h ct) x y
    · rw [if_pos m]
    · rw [if_neg m]; dsimp only; rw [open_tried]
theorem outside_tried (g : Log) (h ct y r) : (g.note k t (.outside h ct y) r).tried =
    if (t.dec k h ct).isRight then g.tried ++ [(h.val, ct)] else g.tried := by
  unfold Log.note Log.try; dsimp only; rw [open_tried]
theorem won (L) (x : SecretCall G) (σ : HiddenStore G × Log) (u : σ.2.bad = true) : Leaves (fun r => r.2.2.bad = true) (noted k (level k L) x σ) :=
  leaves_map _ fun r => note_bad k u x r.1
theorem pk_edge {sp ed hv c} (m : c ∈ ed.map (·.1.1)) (m' : c ∈ hv.map (·.1)) (e x) : pk sp (ed ++ [e]) (hv ++ [x]) c = pk sp ed hv c := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 m
  obtain ⟨w, hw, ew⟩ := List.mem_map.1 m'
  have : (hv.lookup z.1.1).isSome := List.lookup_isSome_iff.2 ⟨w, hw, by simp [ew]⟩
  unfold pk
  rw [List.find?_append, Option.or_of_isSome (List.find?_isSome.2 ⟨z, hz, by simp⟩), List.lookup_append, Option.or_of_isSome this]
theorem classOf_cases (c : ℕ) (y : List Bytes) : ((c, encode y), classOf t c y) ∈ t.made ∨
    classOf t c y = t.names.length ∧ ∀ x ∈ t.made, x.1 ≠ (c, encode y) := by
  unfold classOf
  cases h : t.made.lookup (c, encode y) with
  | some e => obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 h; exact .inl (by simp [e'])
  | none => exact .inr ⟨rfl, fun x m e => by simpa [e] using List.lookup_eq_none_iff.1 h x m⟩
theorem find_ran {n c e : ℕ} (y : List Bytes) (l : e < t.names.length) : (ran t n c y).made.find? (·.2 = e) = t.made.find? (·.2 = e) := by
  show (t.made ++ _).find? _ = _
  rw [List.find?_append]
  cases h : t.made.find? (·.2 = e) with
  | some x => rfl
  | none =>
    have n : classOf t c y ≠ e := (classOf_cases c y).elim (fun m => by simpa using List.find?_eq_none.1 h _ m) fun m => by omega
    simp [n]
theorem nm_new (key) {n c : ℕ} (y : List Bytes) (one : ∀ x ∈ t.made, x.2 < t.names.length ∧ ∀ x' ∈ t.made, x.2 = x'.2 → x.1 = x'.1) :
    nm key (ran t n c y).made (classOf t c y) = (fun u : Stream => u.read 0 64) <$> (key c >>= fun b => pub (.prf b (label "run") (encode y))) := by
  unfold nm
  obtain ⟨x, h⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2
    ⟨((c, encode y), classOf t c y), by simp [ran], by simp⟩ : ((ran t n c y).made.find? (·.2 = classOf t c y)).isSome)
  have e : x.2 = classOf t c y := by simpa using List.find?_some h
  have : x.1 = (c, encode y) := by
    rcases List.mem_append.1 (List.mem_of_find?_eq_some h) with m | m
    · rcases classOf_cases (t := t) c y with m' | m'
      · exact (one x m).2 _ m' e
      · have := (one x m).1; omega
    · rw [List.mem_singleton.1 m]
  obtain ⟨⟨a, b⟩, d⟩ := x; cases this
  rw [h]; rfl
theorem noDraw_readR (z) : NoDraw (readR z) := by rcases z with ⟨_ | _, _⟩ <;> exact fun _ => trivial
theorem noDraw_pk (sp ed hv c) : NoDraw (pk sp ed hv c) := by
  unfold pk; cases sp.lookup c
  · cases ed.find? (·.1.1 = c); exacts [trivial, fun _ => trivial]
  · trivial
theorem getD_rel {α γ : Type} {Rl : α → γ → Prop} {l : List α} {l' : List γ} (h : List.Forall₂ Rl l l') {a c} (d : Rl a c) (n : ℕ) :
    Rl (l.getD n a) (l'.getD n c) := by
  induction h generalizing n with
  | nil => exact d
  | cons u _ ih => cases n; exacts [u, ih _]
theorem xor64_comm (u v : Stream) : xor64 u v = xor64 v u := List.map_congr_left fun _ _ => Fin.ext (congrArg (· % 256) (Nat.xor_comm ..))
theorem xor64_eq (u v : Stream) : xorBytes (u.read 0 64) (v.read 0 64) = xor64 u v := by
  simp only [xorBytes, Stream.read, xor64, List.zipWith_map, List.zipWith_self, Nat.zero_add]
end MoulinHelped.Adaptive.OnBytes.Linking.Name
