import Adaptive.GuessAll
import Model.PF.Prod
/-! Controls: numbers of sets, plays on a small machine, and the game of the KEM on small schemes. -/
namespace Threshold.Moulin.Control
open Skel hiding upd
open Skel.Dist Classical Guess
open E2E (Y upd bytesOf unifT)
open E2E.AK
attribute [local irreducible] unifT

def row (f : Nat) : Nat → List Nat
  | 0 => .replicate (f + 1) 1
  | n + 1 => let r := row f n; 1 :: List.zipWith (· + ·) r.tail r
theorem row_eq (f n : Nat) : ∀ k, k ≤ f → (row f n)[k]? = some (sets n k) := by
  induction n with
  | zero => intro k h; simp [row, sets, List.getElem?_replicate]; omega
  | succ n ih =>
    intro k h
    cases k with
    | zero => simp [row, sets]
    | succ k => simp only [row, List.getElem?_cons_succ, List.getElem?_zipWith, List.getElem?_tail, ih _ h, ih k (by omega), sets]
theorem sets_of {n f : Nat} : sets n f = (row f n).getD f 0 := by rw [List.getD_eq_getElem?_getD, row_eq f n f (Nat.le_refl _)]; rfl
theorem sets_values : sets 5 1 = 6 ∧ sets 25 8 = 1807781 ∧ (2 ^ 88 < sets 100 33 ∧ sets 100 33 < 2 ^ 89) ∧
    2 ^ 126 < sets 128 63 ∧ sets 128 63 < 2 ^ 127 := by
  simp only [sets_of]; decide +kernel
/-- A join on one stored share is refused, also after the corruption of its holder; a second stored share or a second, corrupt party admits it. -/
theorem vouched : let w := fun l : List Nat => { start Unit with files := l.map fun i => ((0, i), [], []) }
    let c : Cmd XQ := .start (1, 0) .join 0 0 0 [] []
    ¬ Vouched (W3 []) (w [0]) c ∧ ¬ Vouched (W3 [0]) (w [0]) c ∧ Vouched (W3 []) (w [0, 1]) c ∧ Vouched (W3 [1]) (w [0]) c := by
  simp [Vouched, Has, W3, Octets.nat]
  decide

/-- T returns x, asks nothing and loses no mass. -/
def Surely {Q A α : Type} (T : Prog Q A α) (x : α) : Prop := ∀ (ρ : Type) (st : Step ρ Q A) s g, (T.run st s).E g = g (x, s)
section
variable {Q A α β : Type} {T : Prog Q A α} {x : α}
theorem Surely.ret : Surely (.ret x : Prog Q A α) x := fun _ _ _ _ => by simp [Prog.run]
theorem Surely.bind (h : Surely T x) {f : α → Prog Q A β} {y} (k : Surely (f x) y) : Surely (T.bind f) y := fun _ _ _ _ => by
  rw [Prog.E_run_bind, h, k]
theorem Surely.map (h : Surely T x) (f : α → β) : Surely (T.map f) (f x) := h.bind .ret
theorem Surely.coin {d : Dist β} (m : d.mass = 1) (h : Surely T x) : Surely (.coin d fun _ => T) x := fun _ _ _ _ => by
  simp only [Prog.run, E_bind, h _ _ _ _, E2E.PF.E_one m]
end
def toy : Machine XQ Bytes := ⟨fun _ _ => [], id, fun e _ _ => .ret (match e with
  | .make => [.reply [2] [7]] | .keygen => [.commit [5], .reply [3] [8]] | _ => [.reply [] []])⟩
/-- A signature is the secret of a party. -/
def check (_ _ s : Bytes) : Prog XQ Y (Option Bool) := .ret (some (s == [7]))
noncomputable def made (w : World Bytes) (i : Nat) : World Bytes := { w with ek := upd w.ek (0, i) (some [2]), secret := upd w.secret (0, i) [7] }
def ran (w : World Bytes) (i : Nat) : World Bytes := { w with
  procs := w.procs ++ [⟨(0, i), ⟨.keygen, 0, [], [2] ++ i :: (head (W3 []) 0 ++ [2, 2, 2]), []⟩, [], [], [5]⟩], files := ((0, i), [3], [8]) :: w.files }
theorem hon {i : Nat} (h : i < 3) : Honest (W3 []) (0, i) := ⟨h, nofun⟩
theorem make_sure {w : World Bytes} {i : Nat} (h : i < 3) (e : w.ek (0, i) = none) :
    Surely (step toy (W3 []) w (.make (0, i))) (.seen [.reply [2] []], made w i) := by
  have m : (iid (unif (MM.univ Y)) 2).mass = 1 := by
    simp only [mass, iid, E_bind, E_map, E_pure, E2E.PF.E_one (mass_unif E2E.PF.univ_ne)]
  simp only [step, if_pos (And.intro (hon h) e)]
  refine Surely.coin m ?_
  simp [toy, Prog.map, Prog.bind, see, replies, orderly, Ev.isFault, made]
  exact .ret
theorem start_sure {w : World Bytes} {i : Nat} (h : i < 3) (e : ∀ j, j < 3 → w.ek (0, j) = some [2]) :
    Surely (step toy (W3 []) w (.start (0, i) .keygen 0 0 0 [] [])) (.seen [.commit [5], .reply [3] []], ran w i) := by
  have r : w.comDescr (W3 []) 0 = some (head (W3 []) 0 ++ [2, 2, 2]) := by
    simp only [World.comDescr, show List.range (W3 [] 0).N = [0, 1, 2] from rfl, List.mapM_cons, e 0 (by decide), e 1 (by decide), e 2 (by decide)]
    rfl
  simp only [step, e i h, World.input, r, Option.map_some, if_pos (hon h)]
  simp [World.run, toy, Prog.map, Prog.bind, see, replies, stored, orderly, Ev.isFault, ran, Octets.nat]
  exact .ret
def cmds : List (Cmd XQ) := [.make (0, 0), .make (0, 1), .make (0, 2), .start (0, 0) .keygen 0 0 0 [] [], .start (0, 1) .keygen 0 0 0 [] []]
/-- The commands l, then the corruption of party 0. -/
def thief : List (Cmd XQ) → Prog (Adaptive (Cmd XQ)) (Ans ⊕ Loot Bytes) (Loot Bytes)
  | [] => .ask (.corrupt (0, 0)) fun a => match a with | .inr x => .ret x | _ => Prog.fail
  | c :: l => .ask (.base c) fun _ => thief l
noncomputable def w3 := made (made (made (start Bytes) 0) 1) 2
theorem thief_runs {τ : Type} (st : St XQ Bytes (Cmd XQ) τ) (t : τ)
    (h : ∀ w c r, Surely (step toy (W3 []) w c) r → Vouched (W3 []) w c → Surely (st (W3 []) (w, t) c) (r.1, r.2, t)) :
    Surely ((thief cmds).via (adaptive some st) (W3 [], start _, t)) (⟨[7], [((0, 0), [3], [8])], [[5]]⟩, corruption (W3 []) (0, 0), ran (ran w3 0) 1, t) := by
  have go : ∀ {w c r l y}, Surely (step toy (W3 []) w c) r → Vouched (W3 []) w c → (∀ p ∈ w.actor c, Honest (W3 []) p) →
      Surely ((thief l).via (adaptive some st) (W3 [], r.2, t)) y → Surely ((thief (c :: l)).via (adaptive some st) (W3 [], w, t)) y := fun a b c d => by
    simp only [thief, Prog.via, adaptive, Option.bind_some]
    rw [if_pos c]
    exact ((h _ _ _ a b).map _).bind d
  have k : ∀ j, j < 3 → w3.ek (0, j) = some [2] := fun j z => by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> simp [w3, made, upd]
  refine go (make_sure (by decide) rfl) trivial nofun (go (make_sure (by decide) (by simp [made, upd, start])) trivial nofun
    (go (make_sure (by decide) (by simp [made, upd, start])) trivial nofun (go (start_sure (w := w3) (by decide) k) nofun ?_
    (go (start_sure (w := ran w3 0) (by decide) k) nofun ?_ ?_))))
  · intro _ e; cases e; exact hon (by decide)
  · intro _ e; cases e; exact hon (by decide)
  · have f : Corruptible (W3 []) (0, 0) := ⟨hon (by decide), by decide⟩
    rw [thief, Prog.via, corruption_shows _ _ _ f,
      shed_keeps (w := ran (ran w3 0) 1) (p := (0, 0)) ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), .inl rfl⟩]
    simp [ran, w3, made, start, upd, Prog.bind, Prog.via]
    exact .ret
theorem won_toy {W : Num → Com} {w : World Bytes} (hW : ∀ d, (W d).Fit) (f : w.flag = false) (a : ∀ P ∈ w.procs, P.said = [] ∧ P.calls = [])
    (b : w.Born toy []) (c : ¬ w.Signed W [] [9]) : Surely (won toy W w check ([], [9], [7])) true := by
  have n : ¬ w.NoGood W := fun z => by
    obtain ⟨P, p, P', p', -, -, -, e⟩ := (needs_honest W w hW).2 (fun P p => by rw [(a P p).1]; exact List.nil_prefix) z
    exact e ((a P p).2.trans (a P' p').2.symm)
  unfold won
  rw [if_neg (by simp [f]), if_pos ⟨n, b, c⟩]
  exact Surely.ret.map _
theorem unsigned {W : Num → Com} {w : World Bytes} (hW : ∀ d, (W d).Fit) (e : w.begun = []) : ¬ w.Signed W [] [9] := fun z => by
  obtain ⟨d, A, H, -, a, -, c⟩ := (needs_honest W w hW).1 _ _ z
  obtain ⟨i, m⟩ := List.exists_mem_of_length_pos (l := H) (by omega)
  have := (c i m).2
  rw [e] at this; cases this
def forge (x : Loot Bytes) : Forgery := ([], [9], x.secret.map (Fin.ofNat 256))
theorem via_map {C R S Q A α β : Type} (impl : S → C → Prog Q A (R × S)) (f : α → β) (T : Prog C R α) : ∀ s,
    (T.map f).via impl s = (T.via impl s).map fun r => (f r.1, r.2) := by
  induction T with
  | ret x => exact fun _ => rfl
  | ask q k ih => intro s; simp only [Prog.map, Prog.bind, Prog.via, Orc.bind_bind] at ih ⊢; simp only [ih]
  | coin d k ih => intro s; simp only [Prog.map, Prog.bind, Prog.via] at ih ⊢; simp only [ih]
/-- **Both games are won after a corruption.** -/
theorem won_after_corruption : chance (stepA toy) (W3 [], start _, ()) (fun o s => won toy s.1 s.2.1 check o) ((thief cmds).map forge) = 1 ∧
    play some (step0 toy) () (fun W o s => won toy W s.1 check o) (W3 []) some
      ((thief cmds).map forge) = 1 := by
  have fit := fit_corruption fit_none (p := (0, 0)) ⟨hon (by decide), by decide⟩
  have o : Honest (corruption (W3 []) (0, 0)) (0, 1) ∧ ¬ Honest (corruption (W3 []) (0, 0)) (0, 0) :=
    ⟨honest_corruption.2 ⟨hon (by decide), by decide⟩, fun z => (honest_corruption.1 z).2 rfl⟩
  unfold chance play Pr stepA
  rw [via_map, via_map]
  refine ⟨(((thief_runs (step0 toy) () (fun _ _ _ a _ => a.map _)).map _).bind (y := true) ?_ ..).trans rfl,
    (((thief_runs (vouch some (step0 toy)) () (fun w _ r a b => ?_)).map _).bind (y := true) ?_ ..).trans rfl⟩
  · exact won_toy fit rfl (by simp [ran, w3, made, start]) (by simp [World.Born, ran, w3, made, start, toy]) (unsigned fit rfl)
  · rw [vouch, if_pos fun _ e => by cases e; exact b]
    exact a.map _
  · unfold ends
    rw [if_neg (by simp [ran, w3, made, start])]
    show Surely (won toy (corruption (W3 []) (0, 0)) (lasting (corruption (W3 []) (0, 0)) _) _ _) _
    exact won_toy fit rfl (by simp [lasting, ran, w3, made, start, o]) ⟨_, List.mem_filter.2
      ⟨List.mem_append_right _ (List.mem_singleton.2 rfl), decide_eq_true o.1⟩, rfl, rfl⟩ (unsigned fit rfl)
/-- Parties 1 and 2 have begun: the forgery wins, and the corruption of party 0 makes the message a signed one. -/
noncomputable def w2 : World Bytes := { ran w3 1 with begun := [((0, 1), [1, 2], [], [9]), ((0, 2), [1, 2], [], [9])] }
theorem lost_by_corruption : chance (stepA toy) (W3 [], w2, ()) (fun o s => won toy s.1 s.2.1 check o) (.ret ([], [9], [7])) = 1 ∧
    chance (stepA toy) (W3 [], w2, ()) (fun o s => won toy s.1 s.2.1 check o) ((thief []).map fun _ => ([], [9], [7])) = 0 := by
  unfold chance Pr stepA
  refine ⟨(won_toy fit_none rfl (by simp [w2, ran, w3, made, start]) (by simp [World.Born, w2, ran, w3, made, start, toy]) ?_ ..).trans rfl, ?_⟩
  · rintro ⟨d, A, L, q, h⟩
    have : L.length ≤ [1, 2].length := q.2.2.1.length_le_of_subset fun i m => by
      have := h i m ⟨q.2.2.2 i m, nofun⟩
      simp [w2] at this ⊢; omega
    exact absurd (Nat.le_trans q.1 this) (show ¬ 3 ≤ 2 by decide)
  · have s : w2.Signed (corruption (W3 []) (0, 0)) [] [9] := ⟨0, [1, 2], [0, 1, 2], by unfold Quorum corruption W3 Com.least; decide, fun i m h => by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by simpa using m
      rcases this with rfl | rfl | rfl
      · exact absurd rfl (honest_corruption.1 h).2
      · simp [w2]
      · simp [w2]⟩
    rw [via_map, thief, Prog.via, corruption_shows _ _ _ ⟨hon (by decide), by decide⟩,
      shed_keeps (w := w2) (p := (0, 0)) ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), .inl rfl⟩]
    simp only [Prog.bind, Prog.via, Prog.map, won]
    rw [if_neg (by simp [w2, ran, w3, made, start]), if_neg fun z => z.2.2 s]
    simp [Prog.run]

/-- The ciphertext is the key. -/
noncomputable def bare : E2E.RO.Kem1 where
  EK := Unit
  DK := Unit
  CT := Ky
  gen := .pure ((), ())
  ok _ := true
  enc _ := (unifT Ky).map fun m => (m, m)
  dec _ c := c
  encI _ m := (m, m)
  enc_eq _ := rfl
/-- One ciphertext, the calls l, and a test of its key. -/
def tries (l : Option (OQ bare)) : Prog (OQ bare) (OA bare) Unit := .ask (.enc (0, 0)) fun a => match a, l with
  | .ct _ c _, none => .ask (.test c (bytesOf (n := 32) c)) fun _ => .ret ()
  | .ct _ c _, some q => .ask q fun _ => .ask (.test c (bytesOf (n := 32) c)) fun _ => .ret ()
  | _, _ => .ret ()
/-- **The key of a shut ciphertext wins, and it wins nothing after the receiver is corrupted.** -/
theorem open_counts : advOpen bare 1 1 (tries none) = 1 ∧ advOpen bare 1 1 (tries (some (.corruption (0, 0) []))) = 0 := by
  constructor <;> simp [advOpen, tries, Pr, Prog.run, kemO, E2E.RO.withKey, bare, upd, E2E.PF.E_one E2E.PF.unifT_mass, E_zero]
end Threshold.Moulin.Control
