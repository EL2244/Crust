import Refine.MoulinMajorityFull.Proof.JoinMsgRun
import Refine.MoulinMajorityFull.Proof.JoinPointsBase
import Refine.MoulinMajorityFull.Proof.JoinPointsRun
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type} {Q : Type} {R : Q → Type} {σ : Type}

theorem runCT_bind (ch : Pick) (ans : (q : Q) → σ → Feed → (R q × σ × Feed) × List Point) (p : Prog Q R α)
    (g : α → Prog Q R β) (s : σ) (f : Feed) : runCT ch ans (p >>= g) s f =
      (let y := runCT ch ans p s f; let z := runCT ch ans (g y.1.1) y.1.2.1 y.1.2.2; (z.1, y.2 ++ z.2)) := by
  induction p generalizing s f with
  | ret a => simp [runCT]; rfl
  | ask q k ih =>
    show (let r := ans q s f; let y := runCT ch ans (k r.1.1 >>= g) r.1.2.1 r.1.2.2; (y.1, r.2 ++ y.2)) = _
    simp only [ih, runCT, List.append_assoc]
  | draw p k ih => exact ih _ _ _

theorem runPT_bind (ch : Pick) (ans : (q : Q) → σ → Feed → (R q × σ × Feed) × List Point) (p : Prog Q R α)
    (g : α → Prog Q R β) (s : σ) (f : Feed) : runPT ch ans (p >>= g) s f =
      (let y := runPT ch ans p s f; let z := runPT ch ans (g y.1.1) y.1.2.1 y.1.2.2; (z.1, y.2 ++ z.2)) := by
  induction p generalizing s f with
  | ret a => simp [runPT]; rfl
  | ask q k ih =>
    show (let r := ans q s f; let y := runPT ch ans (k r.1.1 >>= g) r.1.2.1 r.1.2.2; (y.1, r.2 ++ y.2)) = _
    simp only [ih, runPT, List.append_assoc]
  | draw p k ih =>
    show runPT ch ans (Prog.draw p fun x => k x >>= g) s f = _
    simp only [runPT]
    split_ifs with h
    · rcases f with ⟨_ | ⟨x, u⟩, i⟩
      · exact ih _ _ _
      · exact ih _ _ _
    · exact ih _ _ _

variable (k : Kit G) (X : Tables) (ch : Pick)
def ptsW (p : W G α) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) : List Point :=
  (runCT ch (vaultAtT k X ch) (p.run.run w) b f).2

theorem runCT_vault_fst (p : Prog (Vault G) Vault.Reply α) (b : GameState G × Safe G × KemState G) (f : Feed) :
    (runCT ch (vaultAtT k X ch) p b f).1 = runC ch (vaultAt k X ch) p b f := by
  rw [runCT_fst]
  congr 1
  funext q b f
  exact vaultAtT_fst k X ch q b f

theorem ptsW_bind (p : W G α) (g : α → W G β) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    ptsW k X ch (p >>= g) w b f = ptsW k X ch p w b f ++ match Msg.runW k X ch p w b f with
      | ((some a, w'), b', f') => ptsW k X ch (g a) w' b' f'
      | ((none, _), _, _) => [] := by
  unfold ptsW
  rw [show (p >>= g).run.run w = (p.run.run w >>= fun y => match y.1 with
      | some a => (g a).run.run y.2 | none => pure (none, y.2)) from by
    simp only [OptionT.run_bind, Option.elimM, StateT.run_bind]; congr 1; funext y; rcases y with ⟨_ | a, w'⟩ <;> rfl,
    runCT_bind]
  have e := runCT_vault_fst k X ch (p.run.run w) b f
  unfold Msg.runW
  rw [← e]
  rcases runCT ch (vaultAtT k X ch) (p.run.run w) b f with ⟨⟨⟨_ | a, w'⟩, b', f'⟩, pts⟩
  · simp only; rfl
  · rfl
section Safe
variable (k : Kit G) (X : Tables) (ch : Pick)

theorem runPT_map (ans : (q : Q) → σ → Feed → (R q × σ × Feed) × List Point) (g : α → β) (p : Prog Q R α) (s : σ)
    (f : Feed) : (runPT ch ans (g <$> p) s f).2 = (runPT ch ans p s f).2 := by
  rw [map_eq_pure_bind, runPT_bind]
  exact List.append_nil _

theorem runPT_each_g (n : ℕ) (w : Fin n → String) (parts : Fin n → List Bytes) (r : KemState G) (f : Feed) :
    (runPT ch (safeAnsT k X ch) (each n fun j => (Safe.gAt (w j) (parts j) : Sf G MoulinMajority.Stream)) r f).2 =
      List.ofFn fun j => (.inr (.g (label (w j)) (encode (parts j))) : Point) := by
  induction n generalizing r f with
  | zero => rfl
  | succ n ih =>
    simp only [each]
    rw [runPT_bind]
    have hg : runPT ch (safeAnsT k X ch) (Safe.gAt (w 0) (parts 0) : Sf G MoulinMajority.Stream) r f =
        ((X.fn (.g (label (w 0)) (encode (parts 0))), r, f), [.inr (.g (label (w 0)) (encode (parts 0)))]) := rfl
    rw [hg]
    dsimp only
    rw [runPT_bind]
    dsimp only
    rw [ih (fun j => w j.succ) (fun j => parts j.succ)]
    simp only [List.ofFn_succ, List.singleton_append, List.cons.injEq, true_and]
    exact List.append_nil _

theorem safe_ask_pts (g : Fun) (s : Safe G × KemState G) (f : Feed) : (safeAtT k X ch (.ask g) s f).2 = [.inr g] := rfl

theorem safe_draws_pts (n : ℕ) (x : StreamId) (s : Safe G × KemState G) (f : Feed) : (safeAtT k X ch (.draws n x) s f).2 =
    match x.input with | some y => [.inr (.g (label y.1) (encode (s.1.names.getD n [] :: y.2)))] | none => [] := by
  simp only [safeAtT, Safe.answer]
  rcases x.input with _ | y
  · rfl
  · simp only [Option.elim, Safe.drawn]
    rw [runPT_map]
    rfl

theorem safe_late_pts (n : ℕ) (y : List Bytes) (h : Bool) (s : Safe G × KemState G) (f : Feed) :
    (safeAtT k X ch (.onlinePad n y h) s f).2 = [.inr (.prf (s.1.pairs.getD n []) (label "pad") (encode (y ++ [le 8 (modulus h)])))] := by
  simp only [safeAtT, Safe.answer, Safe.drawn]
  rw [runPT_map]
  rfl

theorem safe_dither_pts (n : ℕ) (y : List Bytes) (row : Row) (s : Safe G × KemState G) (f : Feed) :
    (safeAtT k X ch (.dither n y row) s f).2 =
      List.ofFn fun j : Fin 8 => (.inr (.g (label "dither") (encode (s.1.names.getD n [] :: y ++ [le 2 j]))) : Point) := by
  simp only [safeAtT, Safe.answer]
  rw [runPT_map]
  exact runPT_each_g k X ch 8 _ _ s.2 f
end Safe
section Wide
variable (k : Kit G) (X : Tables) (ch : Pick)
theorem runPT_gAt (w : String) (parts : List Bytes) (r : KemState G) (f : Feed) :
    runPT ch (safeAnsT k X ch) (Safe.gAt w parts : Sf G MoulinMajority.Stream) r f =
      ((X.fn (.g (label w) (encode parts)), r, f), [.inr (.g (label w) (encode parts))]) := rfl
theorem widePts_eq (key : Bytes) : widePts key =
    List.ofFn fun j : Fin 4 => (.inr (.g (label "draw") (encode [key, text "wide", le 2 j])) : Point) := rfl
def sourcePt (s : Safe G) (x : Sixty') : Fun := .g (label "source") (encode [List.ofFn x, s.hedge.1, le 8 s.hedge.2])

theorem runPT_fresh (ans : (q : KemCall G ⊕ Fun) → KemState G → Feed → (Two KemCall.Reply Fun.Ans q × KemState G × Feed) × List Point)
    (r : KemState G) (x : Sixty') (u : List Sixty') (i : ℕ) :
    runPT ch ans (fresh 64 : Sf G Bytes) r ⟨x :: u, i⟩ = ((List.ofFn x, r, ⟨u, i⟩), []) := by
  show runPT ch ans (Prog.draw (unif (Fin 64 → Fin 256)) fun v => Prog.ret (List.ofFn v)) r ⟨x :: u, i⟩ = _
  rw [runPT, dif_pos rfl]
  rfl

def sourced' (s : Safe G) (x : Sixty') : Safe G :=
  { s with hedge := (s.hedge.1, s.hedge.2 + 1), u := X.fn (sourcePt s x), pos := 0 }

theorem runPT_source (s : Safe G) (r : KemState G) (x : Sixty') (u : List Sixty') (i : ℕ) :
    runPT ch (safeAnsT k X ch) (Safe.source true s) r ⟨x :: u, i⟩ = ((sourced' X s x, r, ⟨u, i⟩), [.inr (sourcePt s x)]) := by
  simp only [Safe.source, if_true]
  rw [runPT_bind, runPT_fresh]
  dsimp only
  rw [runPT_bind, runPT_gAt]
  rfl

theorem runPT_next_fresh (s : Safe G) (r : KemState G) (f : Feed) (hp : s.pos = 0) :
    runPT ch (safeAnsT k X ch) (Safe.next true s 64) r f = (((s.u.read 0 64, { s with pos := 64 }), r, f), []) := by
  simp only [Safe.next, if_true, hp, zero_add]
  rw [if_neg (by norm_num), map_pure]
  simp only [hp, zero_add]
  rfl

theorem safe_wide_pts (s : Safe G × KemState G) (f : Feed) (x : Sixty') (u : List Sixty') (hf : f.u = x :: u) :
    (safeAtT k X ch .wideMask s f).2 = .inr (sourcePt s.1 x) :: widePts ((X.fn (sourcePt s.1 x) : MoulinMajority.Stream).read 0 64) := by
  obtain ⟨fu, fi⟩ := f
  simp only at hf
  subst hf
  simp only [safeAtT, Safe.answer]
  rw [runPT_bind, runPT_source]
  dsimp only
  rw [runPT_bind, runPT_next_fresh k X ch _ _ _ rfl]
  dsimp only
  rw [runPT_map, runPT_each_g, widePts_eq]
  rfl
end Wide
end Refine.MoulinMajorityFull
