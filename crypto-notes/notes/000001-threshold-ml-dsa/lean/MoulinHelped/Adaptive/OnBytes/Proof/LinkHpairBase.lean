import MoulinHelped.Proof.LinkHpairBase
import MoulinHelped.Proof.LinkHideRest
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlan
/-! # Levels 3 and 4 as one program over calls under pair keys -/
open Common Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Hpair
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Engine (nth)
open MoulinHelped.Linking.Hide (Only label_ne)
variable {G : Setup} {α β γ ι : Type}

/-- A call under a key in the open, a call under pair key c, and the bytes of pair key c at a fall. Each names the state of the safe. -/
inductive Svc (G : Setup)
  | ask (s : HiddenStore G) (key w y : Bytes) (ok : w ≠ label "pair") | eval (s : HiddenStore G) (c : ℕ) (w y : Bytes) (ok : w ≠ label "pair")
  | «show» (s : HiddenStore G) (c : ℕ)
abbrev Svc.Reply : Svc G → Type | ask .. | eval .. => Stream | «show» .. => Bytes
abbrev LA := Two Cell.Ans Names.Ans
abbrev SA (G : Setup) := Two (Svc.Reply (G := G)) LA
abbrev Sv (G : Setup) := Prog (Svc G ⊕ (Cell ⊕ Names)) (SA G)
def svc (x : Svc G) : Sv G x.Reply := .ask (.inl x) .ret
def side (p : Lv β) : Sv G β := p.via fun z => .ask (.inr z) .ret
theorem run_ok : label "run" ≠ label "pair" := label_ne (by simp [labels]) (by simp [labels]) (by decide)
theorem echo_ok : label "echo" ≠ label "pair" := label_ne (by simp [labels]) (by simp [labels]) (by decide)
theorem pad_ok : label "pad" ≠ label "pair" := label_ne (by simp [labels]) (by simp [labels]) (by decide)
variable (k : Kit G) (s : HiddenStore G)
def askS : (f : Fun) → Sv G f.Ans
  | .prf key w y => if h : w ≠ label "pair" then svc (.ask s key w y h) else side (cells (s.ask (.prf key w y)))
  | f => side (cells (s.ask f))
def pairS (e : ℕ ⊕ Bytes) (w : String) (ok : label w ≠ label "pair") (y : Bytes) : Sv G Stream :=
  e.elim (fun c => svc (.eval s c (label w) y ok)) fun b => svc (.ask s b (label w) y ok)
def nameS (c : ℕ) : Sv G Bytes :=
  (s.made.find? (·.2 = c)).elim (side (bytesOf (.name c))) fun x => (·.read 0 64) <$> pairS s (.inl x.1.1) "run" run_ok x.1.2
def namedS (e : ℕ ⊕ Bytes) : Sv G Bytes := e.elim (nameS s) pure
def gS (e : ℕ ⊕ Bytes) (w : String) (y : List Bytes) : Sv G Stream :=
  namedS s e >>= fun b => side (cells (s.ask (.g (label w) (encode (b :: y)))))
def showS (s : HiddenStore G) (e : (ℕ × Bytes) × (ℕ ⊕ Bytes) × Bytes) : Sv G (HiddenStore G) :=
  if e.1.1 ∈ s.shownPairs.map (·.1) then pure s else s.showPair e <$> svc (.show s e.1.1)
def sourceS (s : HiddenStore G) (x : Source G × ℕ) : Sv G (HiddenStore G) := do
  let b ← x.1.items.mapM (namedS s); (s.showSource x.2 x.1 · b.flatten) <$> fresh 64
def fallen (h : Party G) : HiddenStore G := { s with down := s.down ++ [h], shownKems := s.shownKems ++ s.falling h, pos := 2 ^ 25 }
def fallS (h : Party G) : Sv G (Leak × HiddenStore G) :=
  (s.edges.filter (·.1.1 ∈ s.falling h)).foldlM showS (fallen s h) >>= fun t => (s.unopened h).foldlM sourceS t >>= fun t =>
    (t.leak h ·, t) <$> (ownedBy t.names t.namesOf h).mapM (namedS t)
def gen : (x : SecretCall G) → Sv G (x.Reply × HiddenStore G)
  | .ask f => (·, s) <$> askS s f
  | .run n y => let e := s.pairs.getD n (.inr [])
    if ∃ c, e = .inl c ∧ c ∉ s.shownPairs.map (·.1) then side (cells (s.answer k (.run n y))) else
      (fun u => (s.names.length, { s with names := s.names ++ [.inr (u.read 0 64)], namesOf := s.namesOf ++ [s.pairsOf.getD n none] })) <$>
        pairS s e "run" run_ok (encode y)
  | .tag n y => let e := s.pairs.getD n (.inr [])
    (·.read 0 32, { s with tagged := s.tagged ++ e.getLeft?.toList.map (·, encode y) }) <$> pairS s e "echo" echo_ok (encode y)
  | .check n y τ => (fun u => (decide (τ = u.read 0 32), s)) <$> pairS s (s.pairs.getD n (.inr [])) "echo" echo_ok (encode y)
  | .commitHash n key y => (·.read 0 192, s) <$> gS s (s.names.getD n (.inr [])) (if key then "key" else "seed") y
  | .onlinePad n y h => (fun u => (fun i => u.draw (modulus h) i, s)) <$>
      pairS s (s.pairs.getD n (.inr [])) "pad" pad_ok (encode (y ++ [le 8 (modulus h)]))
  | .draws n x => x.input.elim (pure (0, s)) fun y => (fun u => (fun i => u.draw (modulus x.2.1) i, s)) <$> gS s (s.names.getD n (.inr [])) y.1 y.2
  | .dither n y r => (fun v => (ditherOf r (nth v), s)) <$> each 8 fun j => gS s (s.names.getD n (.inr [])) "dither" (y ++ [le 2 j])
  | .wide n => (MoulinHelped.wideOf ·, s) <$> each 4 fun j => gS s (s.names.getD n (.inr [])) "draw" [text "wide", le 2 j]
  | .disclose n _ => (·, s) <$> namedS s (s.names.getD n (.inr []))
  | .refused n (.inl x) => x.input.elim (pure ([], s)) fun y => (·.refused (modulus x.2.1), s) <$> gS s (s.names.getD n (.inr [])) y.1 y.2
  | .refused n (.inr (y, h)) =>
      (·.refused (modulus h), s) <$> pairS s (s.pairs.getD n (.inr [])) "pad" pad_ok (encode (y ++ [le 8 (modulus h)]))
  | .fall h .. => fallS s h
  | x => side (cells (s.answer k x))
def impl (L : ℕ) : (x : Svc G ⊕ (Cell ⊕ Names)) → Lv (SA G x)
  | .inl (.ask s key w y _) => askAt L s (.prf key w y)
  | .inl (.eval s c w y _) => if L < 4 then pairKey L s c >>= fun b => pub (.prf b w y) else cells (s.own (1, c, w, y))
  | .inl (.show s c) => if L < 4 then pairKey L s c else fresh 64
  | .inr z => call z

theorem via_mapM {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) (f : ι → Prog Q R β) (l : List ι) :
    (l.mapM f).via r = l.mapM fun i => (f i).via r := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, Hop.via_bind, ih, Hop.via_pure]
theorem via_foldlM {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) (f : β → ι → Prog Q R β) (l : List ι) (b : β) :
    (l.foldlM f b).via r = l.foldlM (fun b i => (f b i).via r) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp only [List.foldlM_cons, Hop.via_bind, ih]
variable {L : ℕ}
theorem side_impl (p : Lv β) : (side (G := G) p).via (impl L) = p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask z f ih => exact congrArg (Prog.ask z) (funext ih)
theorem svc_impl (x : Svc G) : (svc x).via (impl L) = impl L (.inl x) := bind_pure (impl L (.inl x))
theorem askS_impl (f : Fun) : (askS s f).via (impl L) = askAt L s f := by
  cases f with
  | prf key w y =>
    rw [askS]; split_ifs with h
    · exact svc_impl _
    · rw [side_impl, askAt, if_neg fun u => h u.2]
  | _ => exact side_impl _
theorem pairS_impl (e w ok y) : (pairS s e w ok y).via (impl L) = pairAt L s e w y := by cases e <;> exact svc_impl _
theorem namedS_impl (e) : (namedS s e).via (impl L) = e.elim (nameOf L s) pure := by
  rcases e with c | b
  · show (nameS s c).via _ = nameOf L s c
    unfold nameS nameOf
    cases s.made.find? (·.2 = c)
    · exact side_impl _
    · simp only [Option.elim_some, Hop.via_map, pairS_impl]
  · rfl
theorem gS_impl (h : L < 6) (e w y) : (gS s e w y).via (impl L) = gAt L s e w y := by
  rw [gS, gAt, if_pos h, Hop.via_bind, namedS_impl]; simp only [side_impl]; rfl
theorem fallS_impl (h3 : ¬ L < 3) (h : Party G) : (fallS s h).via (impl L) = fallAt L s h := by
  have a : (fun (t : HiddenStore G) e => (showS t e).via (impl L)) = fun t e => if e.1.1 ∈ t.shownPairs.map (·.1) then pure t else
      (fun b => if L < 3 then { t with shownPairs := t.shownPairs ++ [(e.1.1, b)] } else t.showPair e b) <$>
        if L < 4 then pairKey L t e.1.1 else fresh 64 := by
    funext t e; unfold showS; split
    · rfl
    · rw [Hop.via_map, svc_impl (.show t e.1.1)]; simp only [impl, h3, if_false]
  have b : (fun (t : HiddenStore G) x => (sourceS t x).via (impl L)) = fun (t : HiddenStore G) (x : Source G × ℕ) =>
      x.1.items.mapM (·.elim (nameOf L t) pure) >>= fun b => (t.showSource x.2 x.1 · b.flatten) <$> fresh 64 := by
    funext t x; simp only [sourceS, Hop.via_bind, via_mapM, namedS_impl, Hop.via_map]; rfl
  simp only [fallS, Hop.via_bind, via_foldlM, a, b, Hop.via_map, via_mapM, namedS_impl]
  rfl
theorem gen_impl (h3 : ¬ L < 3) (h5 : L < 5) (x : SecretCall G) : (gen k s x).via (impl L) = level k L s x := by
  have h6 : L < 6 := by omega
  cases x with
  | ask f => simp only [gen, level, Hop.via_map, askS_impl]
  | run n y => simp only [gen, level]; split <;> simp only [Hop.via_map, pairS_impl, side_impl]
  | tag | onlinePad => simp only [gen, level, drawn, Hop.via_map, pairS_impl]
  | check => simp only [gen, level, Hop.via_map, pairS_impl, if_pos h5]
  | commitHash => simp only [gen, level, Hop.via_map, gS_impl s h6]
  | draws n x => simp only [gen, level]; cases x.input <;> simp only [Option.elim, drawn, Hop.via_map, gS_impl s h6, Hop.via_pure]
  | dither | wide => simp only [gen, level, Hop.via_map, via_each, gS_impl s h6]
  | disclose => simp only [gen, level, Hop.via_map, namedS_impl, if_pos h6]
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [gen, level]; cases x.input <;> simp only [Option.elim, Hop.via_map, gS_impl s h6, Hop.via_pure]
    · simp only [gen, level, Hop.via_map, pairS_impl]
  | fall h => simp only [gen, level, fallS_impl s h3, if_pos h6]
  | _ => exact side_impl _

/-! ## Calls in the open -/
def isAsk : Svc G ⊕ (Cell ⊕ Names) → Bool | .inl (.ask ..) => true | _ => false
theorem calls_side (p : Lv β) (n : ℕ) : Law.Calls isAsk (side (G := G) p) n := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun b _ => ih b
  | ask z f ih => exact ⟨Nat.zero_le _, ih⟩
theorem calls_named (e) : Law.Calls isAsk (namedS s e) 0 := by
  rcases e with c | b
  · show Law.Calls _ (nameS s c) _
    unfold nameS
    cases s.made.find? (·.2 = c)
    · exact calls_side _ _
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · trivial
theorem calls_g (e w y) : Law.Calls isAsk (gS s e w y) 0 := calls_add (m := 0) (calls_named s e) fun _ => calls_side _ _
theorem calls_pair (e w ok y) : Law.Calls isAsk (pairS s e w ok y) 1 := by cases e <;> exact calls_one _
theorem calls_mapM {f : ι → Sv G β} (h : ∀ i, Law.Calls isAsk (f i) 0) (l : List ι) : Law.Calls isAsk (l.mapM f) 0 := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact calls_add (m := 0) (h a) fun _ => calls_add (m := 0) ih fun _ => trivial
theorem calls_foldlM {f : β → ι → Sv G β} (h : ∀ b i, Law.Calls isAsk (f b i) 0) (l : List ι) (b : β) : Law.Calls isAsk (l.foldlM f b) 0 := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih => rw [List.foldlM_cons]; exact calls_add (m := 0) (h b a) ih
theorem calls_gen (x : SecretCall G) : Law.Calls isAsk (gen k s x) 1 := by
  have g (e w y) := Law.calls_mono (calls_g s e w y) (Nat.zero_le 1)
  cases x with
  | ask f =>
    refine Law.calls_map.2 ?_
    cases f with
    | prf key w y => rw [askS]; split_ifs; exacts [calls_one _, calls_side _ _]
    | _ => exact calls_side _ _
  | run n y => simp only [gen]; split; exacts [calls_side _ _, Law.calls_map.2 (calls_pair ..)]
  | tag | onlinePad | check => exact Law.calls_map.2 (calls_pair ..)
  | commitHash => exact Law.calls_map.2 (g ..)
  | draws n x => simp only [gen]; cases x.input; exacts [trivial, Law.calls_map.2 (g ..)]
  | dither | wide => exact Law.calls_map.2 (Law.calls_mono (calls_each fun _ => calls_g ..) (Nat.zero_le 1))
  | disclose => exact Law.calls_map.2 (Law.calls_mono (calls_named ..) (Nat.zero_le 1))
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [gen]; cases x.input; exacts [trivial, Law.calls_map.2 (g ..)]
    · exact Law.calls_map.2 (calls_pair ..)
  | fall h =>
    refine Law.calls_mono (calls_add (m := 0) (calls_foldlM (fun t e => ?_) _ _) fun _ => calls_add (m := 0)
      (calls_foldlM (fun t x => calls_add (m := 0) (calls_mapM (calls_named t) _) fun _ => by exact fun _ _ => trivial) _ _) fun t =>
        Law.calls_map.2 (calls_mapM (calls_named t) _)) (Nat.zero_le 1)
    unfold showS; split
    exacts [trivial, ⟨Nat.zero_le _, fun _ => trivial⟩]
  | _ => exact calls_side _ _
end MoulinHelped.Adaptive.OnBytes.Linking.Hpair
