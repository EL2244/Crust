import Cost.Proof.Range.Real
import Cost.Proof.Range.Certs
/-! # The coins of honest dealers, drawn at first need and kept -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Nilas (ex_bind' ex_if left)
variable {F : Form} {G : Setting} {Q' : Type} {R' : Q' → Type} {J : Port Q' R'}

abbrev KeptAt (G : Setting) := (z : Point G) → Option z.Ans
abbrev Kept (F : Form) := KeptAt F.G
def drawing (e : Label G) (K : KeptAt G) (o : Option (Coins G)) : Prog Q' R' (Coins G × KeptAt G) :=
  o.elim ((fun v => (v, update K (.coins e) (some v))) <$> sample (Point.law (.coins e))) fun v => pure (v, K)
section
variable (lo : (z : Bytes ⊕ Side F.G) → Prog Q' R' (Plain F.G z)) (sg : Party F.G × Bytes → Prog Q' R' (Option Sig))
def bottom : (x : Point F.G ⊕ Party F.G × Bytes) → Kept F → Prog Q' R' (Points F x × Kept F)
  | .inl (.h x), K => (·, K) <$> lo (.inl x) | .inl (.g e op), K => (·, K) <$> lo (.inr (.g e op))
  | .inl (.coins e), K => drawing e K (K (.coins e)) | .inr y, K => (·, K) <$> sg y
def playing (a : Rho × Mat) (x : Move F.G) (s : State F.G × Kept F) : Prog Q' R' (x.Reply × State F.G × Kept F) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((host a x s.1).via (realOn a.2)).serve (bottom lo sg) s.2
theorem serve_playing {α : Type} (a : Rho × Mat) (p : Prog (Move F.G) Move.Reply α) (s : State F.G) (K : Kept F) :
    p.serve (playing lo sg a) (s, K) = (fun r => (r.1.1, r.1.2, r.2)) <$> ((p.serve (host a) s).via (realOn a.2)).serve (bottom lo sg) K := by
  induction p generalizing s K with
  | ret _ => rfl
  | draw l f ih => exact congrArg _ (funext fun b => ih b s K)
  | ask x f ih =>
    change playing lo sg a x (s, K) >>= _ = _ <$> Prog.serve _ (Prog.via _ (host a x s >>= _)) K
    rw [Common.via_bind, Common.serve_seq, playing, bind_map_left, _root_.map_bind]
    exact congrArg (Prog.bind _) (funext fun r => ih r.1.1 r.1.2 r.2)
end
def coinsAt : Rep (KeptAt G) := fun K w => table (maybe coin) (fun e => K (.coins e)) w
def drawCode (c : Code) : Code := orElse (ap .get (.comp .snd .snd) (.comp .snd .fst)) (.pair .snd (.comp .snd .fst))
  (.comp (.pair .snd (.pair (.comp .fst (.comp .snd .fst)) (ap .put (.comp .snd (.comp .snd .fst)) (.pair (.comp .snd (.comp .fst .fst)) (.pair (.num 1) .snd)))))
    (.pair .id (.comp c (.comp .snd (.comp .snd (.comp .snd .fst))))))
/-- On (the code of a point, (a fixed value, the table of coins)). -/
def bottomCode (c lo sg : Code) : Code := .ite (.comp .fst .fst) (.ite (Short.tagIs 1) (.pair (.comp lo (.pair (.num 1) .fst)) .snd)
  (.ite (Short.tagIs 2) (drawCode c) (.pair (.comp sg (.pair (.comp .snd .fst) (.comp .fst .snd))) .snd))) (.pair (.comp lo .fst) .snd)
instance {c lo sg : Code} {a b d : ℕ} [Sized c a] [Sized lo b] [Sized sg d] : Sized (bottomCode c lo sg) (a + 2 * b + d + 200) :=
  ⟨by unfold bottomCode drawCode Short.tagIs; exact Sized.out.trans (by simp only [Nat.size_one, show Nat.size 2 = 2 by decide]; omega)⟩
theorem ex_still {β σ : Type} {p : Prog Q' R' β} {r : Rep β} {S : Rep σ} {s : σ} {v w : Val} {c n} (h : Ex lib 0 J (pair v w) p r c n) (hs : S s w) :
    Ex lib 0 J (pair v w) ((·, s) <$> p) (both r S) (.pair c .snd) (n + 2) :=
  ⟨(h.out.maps (·, s) fun y => (pair y.1 w, y.2 + 1 + 1)).mono (by rintro _ _ j ⟨o, z, ⟨u, u'⟩, rfl, rfl⟩; exact ⟨⟨u, hs⟩, by simp only; omega⟩)⟩
theorem draw_ex [Roomy F] {V : View F} {K : KeptAt V.G} {w fix : Val} (l : Label V.G) (hf : w.fst = fix) (hs : coinsAt K w.snd) : Ex lib 0 J (pair (code (2, l)) w)
    (drawing l K (K (.coins l))) (both coin fun K w => w.fst = fix ∧ coinsAt K w.snd) (drawCode (coin_made (F := F)).code) (2 ^ 30 + 12003000) := by
  have := size_label l
  let S : Rep (KeptAt V.G) := fun K w => w.fst = fix ∧ coinsAt K w.snd
  exact Ex.mono (Ex.caseOption (r := coin) (drawing l K) (n := 1100) ⟨_, _, rfl, hs l, by change 3 + 3 + 1 + 2 * (code l).size + 1 ≤ _; omega⟩
          (Ex.mapBy (((coin_made (F := F)).spec _ _ J (V := V) l).after (k := 7) rfl) fun c => (⟨pair c.w (pair w.fst (w.snd.put (code l).path (pair (num 1) c.w))), _, rfl, ⟨c.ok, hf, fun e => by
              change maybe coin _ (Val.get (Val.put _ (code l).path _) (code e).path)
              rw [get_put]
              by_cases u : e = l
              · subst u; rw [if_pos rfl]; simp only [update_self]; exact ⟨rfl, c.ok⟩
              · rw [if_neg fun x => u (code_inj x)]; simp only [update_of_ne (fun x => u (Point.coins.inj x) : Point.coins e ≠ .coins l)]; exact hs e⟩,
              (by change 1 + (5 + (5 + (5 + (Nat.size 1 + 1 + 1 + 1) + 1) + 1 + 2 * (code l).size + 1) + 1) + 1 ≤ 1120; rw [Nat.size_one]; omega)⟩ :
            Ev lib (pair (pair (code (2, l)) w) c.w) (c.a, update K (.coins l) (some c.a)) (both coin S) (.pair .snd (.pair (.comp .fst (.comp .snd .fst)) (ap .put (.comp .snd (.comp .snd .fst)) (.pair (.comp .snd (.comp .fst .fst)) (.pair (.num 1) .snd))))) 1120))
          fun c => Nilas.ex_pure (⟨pair c.w w, _, rfl, ⟨c.ok, hf, hs⟩, le_rfl⟩ : Ev lib (pair (pair (code (2, l)) w) c.w) (c.a, K) (both coin S) (.pair .snd (.comp .snd .fst)) 5)) (fun _ _ => id) (by omega)
variable [Fine F] {lo : (z : Bytes ⊕ Side F.G) → Prog Q' R' (Plain F.G z)} {sg : Party F.G × Bytes → Prog Q' R' (Option Sig)} {lo' sg' : Code} {W γ α σ : ℕ} {fix : Val}
theorem bottom_hosts (h₀ : ∀ x, ∃ n, Ex lib 0 J (code (0, x)) (lo (.inl x)) asCode lo' n ∧ n + 20 ≤ toll γ (code (0, x)).size)
    (h₁ : ∀ e op, Ex lib 0 J (pair (num 1) (code (1, e, op))) (lo (.inr (.g e op))) asCode lo' (α - 40)) (hα : 40 ≤ α)
    (h₂ : ∀ y, (code y.2).size ≤ W → Ex lib 0 J (pair (code y) fix) (sg y) (sized (wide F)) sg' (σ - 70)) (hσ : 70 ≤ σ) {β : ℕ} (hβ : 2 ^ 30 + 2 ^ 24 ≤ β) :
    Hosts lib 0 (pointPort F W γ α β σ) J (fun k K w => k = 0 ∧ w.fst = fix ∧ coinsAt K w.snd) (bottom lo sg)
      (bottomCode (coin_made (F := F)).code lo' sg') where
  pass _ _ _ h := nomatch h.1
  call x v K w k e hs := by
    obtain rfl : v = pointed x := Sum.inl.inj e.1
    obtain ⟨rfl, hs⟩ := hs
    let S : Rep (Kept F) := fun K w => w.fst = fix ∧ coinsAt K w.snd
    have close {n} (h : Ex lib 0 J (pair (pointed x) w) (bottom lo sg x K) (both ((pointPort F W γ α β σ).reply x) S)
        (bottomCode (coin_made (F := F)).code lo' sg') n) (l : n + 1 ≤ (pointPort F W γ α β σ).fee x) :=
      h.out.mono fun y z j ⟨a, b⟩ => (⟨a.1, 0, ⟨rfl, a.2⟩, by omega⟩ : (pointPort F W γ α β σ).reply x y.1 z.1.fst ∧
        ∃ k', (k' = 0 ∧ S y.2 z.1.snd) ∧ z.2 + 1 + j + k' ≤ (pointPort F W γ α β σ).fee x + 0)
    have s₂ : Nat.size 2 = 2 := by decide
    rcases x with (x | ⟨l, op⟩ | l) | y
    · obtain ⟨n, a, b⟩ := h₀ x
      exact close (ex_zero (k := 3) rfl (ex_still (S := S) (a.after (k := 1) rfl) hs)) (by simp only [pointPort]; omega)
    · exact close (ex_pos (w := num 1) (k := 3) rfl (by simp) (ex_pos (Short.run_tag 1 1 _ w) (by simp) (ex_still (S := S) ((h₁ l op).after (k := 4) rfl) hs)))
        (by simp only [pointPort, Nat.size_one]; omega)
    · have a := draw_ex (V := F.view) (J := J) l hs.1 hs.2
      have b := a.mono (fun _ _ => id) (show _ ≤ β - 100 by omega)
      exact close (ex_pos (w := num 2) (k := 3) rfl (by simp) (ex_zero (Short.run_tag 2 1 _ w) (ex_pos (Short.run_tag 2 2 _ w) (by simp) b)))
        (by simp only [pointPort, Nat.size_one, s₂]; omega)
    · exact close (ex_pos (w := num 8) (k := 3) rfl (by simp) (ex_zero (Short.run_tag 8 1 _ w) (ex_zero (Short.run_tag 8 2 _ w)
        (ex_still (S := S) ((h₂ y (e.2 y rfl)).after (k := 7) (by rw [← hs.1]; rfl)) hs))))
        (by simp only [pointPort, Nat.size_one, s₂, show Nat.size 8 = 4 by decide]; omega)
/-- The world, the state of the game, the identity keys and the coins. -/
def desk (W : ℕ) : Rep (((Rho × Mat) × Ring F) × State F.G × Kept F) := fun s w =>
  world s.1.1 w.fst ∧ state W s.2.1 w.snd.fst ∧ table keyPair s.1.2 w.snd.snd.fst ∧ coinsAt s.2.2 w.snd.snd.snd
def playCode (c c' : Code) : Code := .comp (.pair (.comp .fst (.comp .fst .snd)) (.pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .snd (.comp .fst .snd)) (.comp .snd .snd))))
  (.pair .id (.comp (.serve (viaCode c (.comp .fst .snd) (realCode F)) c') (.pair (.pair .fst (.pair (.comp .fst .snd) (.comp .fst (.comp .snd .snd)))) (.comp .snd (.comp .snd .snd)))))
instance {c c' : Code} {a b : ℕ} [Sized c a] [Sized c' b] : Sized (playCode (F := F) c c') (a + b + 90200) := ⟨by unfold playCode; exact Sized.out.trans (by omega)⟩
theorem play_ex (hH : HostCode F) {c' : Code} {s : ((Rho × Mat) × Ring F) × State F.G × Kept F} {w : Val} (hs : desk W s w) {β : ℕ}
    (H : Hosts lib 0 (pointPort F W γ α β σ) J (fun k K t => k = 0 ∧ t.fst = w.snd.snd.fst ∧ coinsAt K t.snd) (bottom lo sg) c')
    (x : Move F.G) (hx : ¬ x.isHash) (hn : Neat x) (hw : (code x).size ≤ W) :
    Ex lib 0 J (pair (code x) w) ((fun r => (r.1, s.1, r.2)) <$> playing lo sg s.1.1 x s.2) (fun r z => both (sized (wide F)) (desk W) r z ∧ Shows x r.1) (playCode (F := F) hH.code c')
      (hostFee F W (realFees F W γ α β σ) + 60) := ⟨by
  have a := Ex.via (ct := .comp .fst .snd) (H := ⟨_, 3, rfl, le_rfl, real_vias (W := W) (γ := γ) (α := α) (β := β) (σ := σ) hs.1⟩) (h := host_shows (hH.spec W _ s.1.1 w.fst s.2.1 w.snd.fst x hx hn hw hs.1 hs.2.1))
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (run lib (.serve _ _) (pair (pair (code x) (pair w.fst w.snd.fst)) w.snd.snd)) _) _) _)
  rw [run_serve, playing]
  refine (((((Sim.serve H a.out s.2.2 w.snd.snd 0 0 ⟨rfl, rfl, hs.2.2.2⟩).maps _ _).right' _).right' _).right' _).left _ ?_
  rintro _ _ j ⟨_, ⟨_, ⟨_, ⟨r, z, ⟨j₁, _, ⟨⟨⟨p₁, p₂⟩, p₃⟩, p₄⟩, ⟨rfl, p₅, p₇⟩, p₆⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  exact ⟨⟨⟨p₁, hs.1, p₂, p₅ ▸ hs.2.2.1, p₇⟩, p₃⟩, by simp only; omega⟩⟩

/-! ## The law -/
omit [Fine F]
section
variable {Q α : Type} {R : Q → Type}
def keptAt (z : Point G) (K : KeptAt G) : Prog Q R (z.Ans × KeptAt G) :=
  (K z).elim ((fun v => (v, update K z (some v))) <$> sample (Point.law z)) fun v => pure (v, K)
/-- G goes to the further oracles, and the other points are drawn and kept. -/
def heldP : (z : Q ⊕ Point G) → KeptAt G → Prog (Q ⊕ Side G) (Two R Side.Ans) (Two R Point.Ans z × KeptAt G)
  | .inl x, K => (·, K) <$> call (R := Two R Side.Ans) (.inl x)
  | .inr (.g e op), K => (·, K) <$> call (R := Two R Side.Ans) (.inr (.g e op))
  | .inr (.coins e), K => keptAt (.coins e) K | .inr (.h x), K => keptAt (.h x) K
def Split (T K : KeptAt G) (S : (z : Side G) → Option z.Ans) : Prop := (∀ e op, T (.g e op) = S (.g e op)) ∧ ∀ z, (∀ e op, z ≠ .g e op) → T z = K z
theorem kept_eq (p : Prog (Q ⊕ Point G) (Two R Point.Ans) α) : ∀ (T K : KeptAt G) (S : (z : Side G) → Option z.Ans), Split T K S →
    Prod.fst <$> p.serve (keeps Point.law) T = Prod.fst <$> (Prod.fst <$> p.serve heldP K).serve (keeps Side.law) S := by
  induction p with
  | ret _ => exact fun _ _ _ _ => rfl
  | draw l f ih => exact fun T K S a => congrArg _ (funext fun y => ih y T K S a)
  | ask z f ih =>
    intro T K S a
    have own (z : Point G) (hz : ∀ e op, z ≠ .g e op) (f : z.Ans → Prog (Q ⊕ Point G) (Two R Point.Ans) α)
        (ih : ∀ y T K S, Split T K S → Prod.fst <$> (f y).serve (keeps Point.law) T = Prod.fst <$> (Prod.fst <$> (f y).serve heldP K).serve (keeps Side.law) S) :
        Prod.fst <$> (keeps (V := R) Point.law (.inr z) T).bind (fun r => (f r.1).serve (keeps Point.law) r.2) =
          Prod.fst <$> (Prod.fst <$> (keptAt z K).bind fun r => (f r.1).serve heldP r.2).serve (keeps Side.law) S := by
      rw [keeps, keptAt, ← a.2 z hz]
      cases T z
      · exact congrArg (Prog.draw _) (funext fun y => ih y (update T z (some y)) (update K z (some y)) S ⟨fun e op => (update_of_ne (hz e op).symm ..).trans (a.1 e op),
          fun z' h' => by
            by_cases u : z' = z
            · subst u; simp only [update_self]
            · simp only [update_of_ne u, a.2 z' h']⟩)
      · exact ih _ T K S a
    rcases z with x | x | ⟨e, op⟩ | e
    · exact congrArg (Prog.ask (R := R) x) (funext fun y => ih y T K S a)
    · exact own (.h x) (fun _ _ => nofun) f ih
    · change Prod.fst <$> (keeps (V := R) Point.law (.inr (.g e op)) T).bind (fun r => (f r.1).serve (keeps Point.law) r.2) =
        Prod.fst <$> (keeps (V := R) Side.law (.inr (.g e op)) S).bind fun r => (Prod.fst <$> (f r.1).serve heldP K).serve (keeps Side.law) r.2
      rw [keeps, keeps, ← a.1 e op]
      cases T (.g e op)
      · exact congrArg (Prog.draw _) (funext fun y => ih y (update T (.g e op) (some y)) K (update S (.g e op) (some y)) ⟨fun e' op' => by
            by_cases u : (e', op') = (e, op)
            · cases u; simp only [update_self]
            · have h₁ : Point.g (G := G) e' op' ≠ .g e op := fun w => u (by cases w; rfl)
              have h₂ : Side.g (G := G) e' op' ≠ .g e op := fun w => u (by cases w; rfl)
              simp only [update_of_ne h₁, update_of_ne h₂, a.1], fun z h => (update_of_ne (h e op) ..).trans (a.2 z h)⟩)
      · exact ih _ T K S a
    · exact own (.coins e) (fun _ _ => nofun) f ih
theorem aside_kept (p : Prog (Q ⊕ Point G) (Two R Point.Ans) α) : aside Point.law p = aside Side.law (Prod.fst <$> p.serve heldP fun _ => none) :=
  kept_eq p _ _ _ ⟨fun _ _ => rfl, fun _ _ => rfl⟩
end
end Cost.Range
