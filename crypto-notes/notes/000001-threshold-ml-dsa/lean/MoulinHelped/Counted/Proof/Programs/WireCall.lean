import MoulinHelped.Counted.Proof.Programs.SeatSet
import MoulinHelped.Counted.Proof.Programs.WireStep
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs.Wire
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {E : Library} {δ : ENNReal} {φ : Fees} {v w : Val} {c c' c'' d e : Code} {a b i m m' m'' n n' s β π : ℕ}
  {S : _root_.Cost.Rep (Wires G)} {y : Bytes} {p p' : List Bytes} {j : Party G}

theorem body_size {x : Message G} (h : body x w) : w.size ≤ 2 ^ 41 := by
  obtain ⟨a, b, c, d, e, f, rfl, h1, h2, h3, h4, h5, h6⟩ := h
  have := h1.1.2; have := h2.1.2; have := h3.1; have := h4.1.2; have := h4.2.1.2; have := h5.2; have := h6.1.2
  rw [h4.2.2]; simp only [tuple, List.foldr, Val.size, Nat.size_zero]; omega
theorem common_size {x : Broadcast G} (h : common β x w) : w.size ≤ 2 ^ 41 + 2 * β := by
  obtain ⟨a, b, c, d, e, f, g, h, i, rfl, h1, h2, h3, h4, h5, h6, h7, h8, y, p, -, h9⟩ := h
  have := h1.1.2; have := h2.1.2; have := h3.1; have := h4.1; have := h7.1; have := h8.1.2
  have : i.size ≤ β + (2 ^ 21 + 16) + 1 := Narrow'.out _ _ h9
  have : e.size ≤ 8 * 64 + 2 := h5 ▸ Small.out (α := Fin 64 → Fin 256) x.sid
  have : f.size ≤ 2 ^ 10 := h6.1 ▸ range_size h6.2
  have := Small.out x.fast
  simp only [tuple, List.foldr, Val.size, Nat.size_zero]; omega
def privAt (l : Link G) : _root_.Cost.Rep (Private G) := if l.runBelow.isLeft then privE else priv
theorem priv_size [Fair G] {l : Link G} {x : Private G} (h : privAt l x w) : w.size ≤ 2 ^ 45 + 2 ^ 41 := by
  unfold privAt at h; split_ifs at h
  all_goals
    obtain ⟨a, b, c, rfl, h1, h2, h3⟩ := h
    have := h1.2; have := h2.1.1; have := h2.2.1.1; have : c.size ≤ 2 ^ 17 := Narrow'.out _ _ h3
    rw [h2.2.2]; simp only [tuple, List.foldr, Val.size, Nat.size_zero]; omega
theorem bytes_size {n : ℕ} (h : y.length ≤ n) : (code y).size ≤ 8 * n + 2 := (sized_pack.2 ⟨rfl, by omega⟩ : sized (8 * n + 2) y _).2
theorem link_size [Fair G] {l : Link G} (h : link β l w) : w.size ≤ 2 ^ 22 := by
  obtain ⟨a, c, e, g, i, j, k, rfl, h1, -, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have := seat_size l.party; have := h1.1.2; have := h2.1.2; have := h3.2; have := bytes_size h4.1; have := bytes_size h4.2.1
  have := bytes_size h4.2.2; have := Small.out l.fast
  have := h5.2; have := h6.2; have := h7.2; have := h8.2; have := range_size h9
  simp only [tuple, List.foldr, Val.size, Nat.size_zero]; omega

abbrev secCode (t : ℕ) (c : Code) : Code := tagged 1 (.comp .ask (.pair (.num t) (.pair (.num 1) c)))
theorem wHash (h : Ev E v y (sized (big β)) c m) : Wt E δ β φ v S (down (.sec (.hash y))) (sized (α := Bytes) 520) S
    (secCode 8 (.pair (.num 10) c)) (m + big β + φ.ora + 50) :=
  wMono (wLe (wSec (s := big β + 6) 8 φ.ora rfl rfl ((evTag 10).two h) fun _ ⟨_, _, e, u, u'⟩ => by
    subst e u; exact ⟨⟨rfl, u'⟩, by have := u'.2; simp only [Val.size, show Nat.size 10 = 4 by decide]; omega⟩)
    (by simp only [show Nat.size 10 = 4 by decide]; omega)) (fun _ _ u => u.1) fun _ _ => id
theorem wAsk {x : Bytes} (h : Ev E v (1, x, y) (sized (2 ^ 14)) c m) : Wt E δ β φ v S (down (.sec (.ask (.g x y)))) stream S
    (secCode 0 (.pair (.num 0) c)) (m + 2 ^ 14 + φ.sec + 50) :=
  wLe (wSec (s := 2 ^ 14 + 6) 0 φ.sec rfl rfl ((evTag 0).two h) fun _ ⟨_, _, e, u, u'⟩ => by
    subst e u; exact ⟨⟨rfl, u'⟩, by have := u'.2; simp only [Val.size, Nat.size_zero]; omega⟩) (by simp only [Nat.size_zero]; omega)
theorem wHedge (h : Ev E v y (sized β) c m) (h' : Ev E v i (sized β) c' m') : Wt E δ β φ v S (down (.sec (.hedge y i))) (any (α := Unit)) S
    (secCode 8 (.pair (.num 11) (.pair c c'))) (m + m' + 2 * β + φ.ora + 50) :=
  wLe (wSec (s := 2 * β + 7) 8 φ.ora rfl rfl ((evTag 11).two (h.two h')) fun _ ⟨_, _, e, u, _, _, e', g, g'⟩ => by
    subst e u e'; exact ⟨⟨rfl, g, g'⟩, by have := g.2; have := g'.2; simp only [Val.size, show Nat.size 11 = 4 by decide]; omega⟩)
    (by simp only [show Nat.size 11 = 4 by decide]; omega)
theorem wSource : Wt E δ β φ v S (down (.sec .source)) (any (α := Unit)) S (secCode 8 (.pair (.num 12) (.num 0))) (φ.ora + 50) :=
  wLe (wSec (s := 8) 8 φ.ora rfl rfl (tupTag 12 tupNil) fun _ ⟨_, _, e, u, g⟩ => by cases e; cases u.1; cases g; exact ⟨rfl, by decide⟩) (by omega)
theorem wNonce : Wt E δ β φ v S (down (.sec .nonce)) (fun (y : Bytes) w => sized 520 y w ∧ y.length = 64) S
    (secCode 8 (.pair (.num 13) (.num 0))) (φ.ora + 50) :=
  wMono (wLe (wSec (s := 8) 8 φ.ora rfl rfl (tupTag 13 tupNil) fun _ ⟨_, _, e, u, g⟩ => by cases e; cases u.1; cases g; exact ⟨rfl, by decide⟩)
    (by omega)) (fun _ _ u => u) fun _ _ => id
theorem wSeed : Wt E δ β φ v S (down (.sec .seed)) (cnt (α := ℕ)) S (secCode 8 (.pair (.num 14) (.num 0))) (φ.ora + 50) :=
  wLe (wSec (s := 8) 8 φ.ora rfl rfl (tupTag 14 tupNil) fun _ ⟨_, _, e, u, g⟩ => by cases e; cases u.1; cases g; exact ⟨rfl, by decide⟩) (by omega)
theorem wEnc {x : Party G ⊕ Bytes} (h : Ev E v x (sized (2 ^ 14)) c m) : Wt E δ β φ v S (down (.sec (.enc x)))
    (maybe (_root_.Cost.both (sized (α := Bytes) (2 ^ 14)) (cnt (α := ℕ)))) S (secCode 8 (.pair (.num 15) c)) (m + 2 ^ 15 + φ.ora) :=
  wLe (wSec (s := 2 ^ 14 + 6) 8 φ.ora rfl rfl ((evTag 15).two h) fun _ ⟨_, _, e, u, u'⟩ => by
    subst e u; exact ⟨⟨rfl, u'⟩, by have := u'.2; simp only [Val.size, show Nat.size 15 = 4 by decide]; omega⟩)
    (by simp only [show Nat.size 15 = 4 by decide]; omega)
theorem wPair (h : Ev E v j (sized 301) c m) (h' : Ev E v y (sized (2 ^ 14)) c' m') (h'' : Ev E v i cnt c'' m'')
    (g : Ev E v p (parts β) d n) (g' : Ev E v p' (parts β) e n') : Wt E δ β φ v S (down (.sec (.pair j y i p p'))) (cnt (α := ℕ)) S
      (secCode 8 (.pair (.num 16) (.pair c (.pair c' (.pair c'' (.pair d (.pair e (.num 0))))))))
      (m + m' + m'' + n + n' + 2 * big β + 2 ^ 15 + φ.ora) := by
  refine wLe (wSec (s := 2 * big β + 2 ^ 14 + 700) 8 φ.ora rfl rfl
    (tupTag 16 (tupCons h (tupCons h' (tupCons h'' (tupCons g (tupCons g' tupNil)))))) ?_) (by omega)
  rintro _ ⟨_, _, rfl, ⟨rfl, t⟩, _, _, rfl, ⟨rfl, u0⟩, _, _, rfl, u1, _, _, rfl, u2, _, _, rfl, u3, _, _, rfl, u4, rfl⟩
  exact ⟨⟨_, _, _, _, rfl, u1, u2, u3, u4⟩, by
    have := u1.2; have := u2.2; have := u3.1.2; have := u4.1.2; simp only [Val.size, Nat.size_zero] at *; omega⟩
theorem wOutside (h : Ev E v j (sized β) c m) (h' : Ev E v y (sized (2 ^ 14)) c' m') (g : Ev E v p (parts β) d n) :
    Wt E δ β φ v S (down (.sec (.outside j y p))) (sized (α := Bytes) 520) S (secCode 8 (.pair (.num 17) (.pair c (.pair c' (.pair d (.num 0))))))
      (m + m' + n + β + big β + 2 ^ 15 + φ.ora) := by
  refine wLe (wSec (s := β + big β + 2 ^ 14 + 20) 8 φ.ora rfl rfl (tupTag 17 (tupCons h (tupCons h' (tupCons g tupNil)))) ?_) (by omega)
  rintro _ ⟨_, _, rfl, ⟨rfl, t⟩, _, _, rfl, ⟨rfl, u0⟩, _, _, rfl, u1, _, _, rfl, u3, rfl⟩
  exact ⟨⟨_, _, rfl, u1, u3⟩, by have := u1.2; have := u3.1.2; simp only [Val.size, Nat.size_zero] at *; omega⟩
theorem wRun (h : Ev E v i cnt c m) (g : Ev E v p (parts β) d n) : Wt E δ β φ v S (down (.sec (.run i p))) (cnt (α := ℕ)) S
    (secCode 8 (.pair (.num 18) (.pair c (.pair d (.num 0))))) (m + n + big β + 400 + φ.ora) := by
  refine wLe (wSec (s := big β + 320) 8 φ.ora rfl rfl (tupTag 18 (tupCons h (tupCons g tupNil))) ?_) (by omega)
  rintro _ ⟨_, _, rfl, ⟨rfl, t⟩, _, _, rfl, u1, _, _, rfl, u3, rfl⟩
  exact ⟨⟨_, _, rfl, u1, u3⟩, by have := u1.2; have := u3.1.2; simp only [Val.size, Nat.size_zero] at *; omega⟩
theorem wTag (h : Ev E v i cnt c m) (g : Ev E v p (parts β) d n) : Wt E δ β φ v S (down (.sec (.tag i p))) (sized (α := Bytes) 520) S
    (secCode 8 (.pair (.num 19) (.pair c (.pair d (.num 0))))) (m + n + big β + 400 + φ.ora) := by
  refine wLe (wSec (s := big β + 320) 8 φ.ora rfl rfl (tupTag 19 (tupCons h (tupCons g tupNil))) ?_) (by omega)
  rintro _ ⟨_, _, rfl, ⟨rfl, t⟩, _, _, rfl, u1, _, _, rfl, u3, rfl⟩
  exact ⟨⟨_, _, rfl, u1, u3⟩, by have := u1.2; have := u3.1.2; simp only [Val.size, Nat.size_zero] at *; omega⟩
theorem wCheck (h : Ev E v i cnt c m) (g : Ev E v p (parts β) d n) (h' : Ev E v y (sized β) c' m') :
    Wt E δ β φ v S (down (.sec (.check i p y))) (sized (α := Bool) 2) S (secCode 8 (.pair (.num 20) (.pair c (.pair d (.pair c' (.num 0))))))
      (m + n + m' + β + big β + 400 + φ.ora) := by
  refine wLe (wSec (s := β + big β + 320) 8 φ.ora rfl rfl (tupTag 20 (tupCons h (tupCons g (tupCons h' tupNil)))) ?_) (by omega)
  rintro _ ⟨_, _, rfl, ⟨rfl, t⟩, _, _, rfl, u1, _, _, rfl, u3, _, _, rfl, u4, rfl⟩
  exact ⟨⟨_, _, _, rfl, u1, u3, u4⟩, by have := u1.2; have := u3.1.2; have := u4.2; simp only [Val.size, Nat.size_zero] at *; omega⟩
theorem wBrief {x : Bool} (h : Ev E v i cnt c m) (h' : Ev E v x (sized 2) c' m') (g : Ev E v p (parts β) d n) :
    Wt E δ β φ v S (down (.sec (.commitHash i x p))) (sized (α := Bytes) 1600) S (secCode 8 (.pair (.num 21) (.pair c (.pair c' (.pair d (.num 0))))))
      (m + m' + n + big β + 400 + φ.ora) := by
  refine wLe (wSec (s := big β + 320) 8 φ.ora rfl rfl (tupTag 21 (tupCons h (tupCons h' (tupCons g tupNil)))) ?_) (by omega)
  rintro _ ⟨_, _, rfl, ⟨rfl, t⟩, _, _, rfl, u1, _, _, rfl, ⟨rfl, u2⟩, _, _, rfl, u3, rfl⟩
  exact ⟨⟨_, _, rfl, u1, u3⟩, by have := u1.2; have := u3.1.2; simp only [Val.size, Nat.size_zero] at *; omega⟩
theorem wRefused {x : StreamId ⊕ List Bytes × Bool} (h : Ev E v i cnt c m) (h' : Ev E v x (sized (2 ^ 12)) c' m') :
    Wt E δ β φ v S (down (.sec (.refused i x))) (sized (α := Bytes) (2 ^ 26)) S (secCode 8 (.pair (.num 27) (.pair c (.pair c' (.num 0)))))
      (m + m' + 2 ^ 12 + 400 + φ.sec) := by
  refine wLe (wSec (s := 2 ^ 12 + 320) 8 φ.sec rfl rfl (tupTag 27 (tupCons h (tupCons h' tupNil))) ?_) (by omega)
  rintro _ ⟨_, _, rfl, ⟨rfl, t⟩, _, _, rfl, u1, _, _, rfl, u3, rfl⟩
  exact ⟨⟨_, _, rfl, u1, u3⟩, by have := u1.2; have := u3.2; simp only [Val.size, Nat.size_zero] at *; omega⟩

theorem wMatrix {rho : Shared.Gauss.Key} (h : Ev E v rho (sized 300) c m) (e : 400 ≤ big β) :
    Wt E δ β φ v S (down (.ora (.a rho))) (sized (α := Mat) (2 ^ 18)) S
      (tagged 1 (.comp .ask (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.pair (.num 1) c)))))) (m + 400 + φ.ora) := by
  refine wLe (wDown (s := 320) ((evTag 0).two ((evTag 0).two ((evTag 0).two ((evTag 1).two h)))) ?_)
    (by simp only [Nat.size_one, Nat.size_zero, vaultPort, port]; omega)
  rintro _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, rfl, u⟩
  change (code rho).size ≤ 300 at u
  refine ⟨⟨rfl, rfl, rfl, rfl, ?_⟩, by simp [Val.fst, Linking.Vault.isOra], ?_⟩ <;>
    simp only [Val.size, Val.snd, Nat.size_one, Nat.size_zero] <;> omega
theorem wCount : Wt E δ β φ v S (down .count) (cnt (α := ℕ)) S (tagged 1 (.comp .ask (.pair (.num 1) (.num 0)))) (30 + φ.ora) :=
  wLe (wDown (s := 8) (tupTag 1 tupNil) fun _ ⟨_, _, e, u, g⟩ => by
    cases e; cases u.1; cases g; exact ⟨rfl, by simp [Val.fst, Linking.Vault.isOra], by decide⟩) (by simp only [vaultPort, port]; omega)
theorem wLook : Wt E δ β φ v S (down .look) looked S (tagged 1 (.comp .ask (.pair (.num 2) (.num 0)))) (30 + φ.ora) :=
  wLe (wDown (s := 8) (tupTag 2 tupNil) fun _ ⟨_, _, e, u, g⟩ => by
    cases e; cases u.1; cases g; exact ⟨rfl, by simp [Val.fst, Linking.Vault.isOra], by decide⟩) (by simp only [vaultPort, port]; omega)
theorem wStart {t : Task G} (h : Ev E v j (sized β) c m) (h' : Ev E v t (draft β) c' m') : Wt E δ β φ v S (down (.start j t)) (started j t) S
    (tagged 1 (.comp .ask (.pair (.num 3) (.pair (.num 1) (.pair c (.pair c' (.num 0))))))) (m + m' + 2 * β + 2 ^ 18 + φ.move) := by
  refine wLe (wDown (s := 2 * β + 2 ^ 17 + 20) ((evTag 3).two (tupTag 1 (tupCons h (tupCons h' tupNil)))) ?_)
    (by simp only [show Nat.size 3 = 2 by decide, vaultPort, port]; omega)
  rintro _ ⟨_, _, rfl, rfl, _, _, rfl, ⟨rfl, t⟩, _, _, rfl, ⟨rfl, u0⟩, _, _, rfl, u1, rfl⟩
  exact ⟨⟨rfl, _, rfl, u1⟩, by simp [Val.fst, Linking.Vault.isOra], by
    have := u1.1.2; simp only [Val.size, Nat.size_zero, show Nat.size 3 = 2 by decide] at *; omega⟩
theorem wWave {ts : List ℕ} (h : Ev E v i cnt c m) (h' : Ev E v ts (fits (16 * β) (many (sized 9) β)) c' m') (g : Ev E v y (sized β) d n) :
    Wt E δ β φ v S (down (.sign i ts y)) (waved ts) S
      (tagged 1 (.comp .ask (.pair (.num 4) (.pair (.num 7) (.pair c (.pair c' (.pair d (.num 0)))))))) (m + m' + n + 17 * β + 400 + φ.move) := by
  refine wLe (wDown (s := 17 * β + 330) ((evTag 4).two (tupTag 7 (tupCons h (tupCons h' (tupCons g tupNil))))) ?_)
    (by simp only [show Nat.size 4 = 3 by decide, vaultPort, port]; omega)
  rintro _ ⟨_, _, rfl, rfl, _, _, rfl, ⟨rfl, t⟩, _, _, rfl, u0, _, _, rfl, u1, _, _, rfl, u2, rfl⟩
  exact ⟨⟨rfl, _, _, _, rfl, u0, u1, u2⟩, by simp [Val.fst, Linking.Vault.isOra], by
    have := u0.2; have := u1.2; have := u2.2; simp only [Val.size, Nat.size_zero, show Nat.size 4 = 3 by decide] at *; omega⟩
theorem wPeek {x : Broadcast G} (h : Ev E v i cnt c m) (h' : Ev E v x (common β) c' m') : Wt E δ β φ v S (down (.peek i x)) step S
    (tagged 1 (.comp .ask (.pair (.num 10) (.pair (.num 30) (.pair c (.pair c' (.num 0))))))) (m + m' + 2 * β + 2 ^ 42 + φ.move / 2) := by
  refine wLe (wDown (s := 2 * β + 2 ^ 41 + 400) ((evTag 10).two (tupTag 30 (tupCons h (tupCons h' tupNil)))) ?_)
    (by simp only [show Nat.size 10 = 4 by decide, vaultPort, port]; omega)
  rintro _ ⟨_, _, rfl, rfl, _, _, rfl, ⟨rfl, t⟩, _, _, rfl, u0, _, _, rfl, u1, rfl⟩
  exact ⟨⟨rfl, _, _, rfl, u0, u1⟩, by simp [Val.fst, Linking.Vault.isOra], by
    have := u0.2; have := common_size u1; simp only [Val.size, Nat.size_zero, show Nat.size 10 = 4 by decide] at *; omega⟩
def stepFee (φ : Fees) (l : Link G) : ℕ := if l.fast ∧ l.runBelow.isRight then φ.move / 2 else φ.move
variable [Fair G] {l : Link G}
theorem wStep {x : Broadcast G} {z : Private G} {d' j} (h : Ev E v l (link β) c m) (h' : Ev E v x (common β) c' m') (g : Ev E v z (privAt l) d n)
    (g' : Ev E v l.extra vals d' j) : Wt E δ β φ v S (down (.step l x z)) said S
      (tagged 1 (.comp .ask (.pair (.num 5) (.pair c (.pair c' (.pair d (.pair d' (.num 0))))))))
      (m + m' + n + j + 2 * β + (2 ^ 45 + 2 ^ 42 + 2 ^ 31) + stepFee φ l) := by
  refine wLe (wDown (s := 2 * β + 2 ^ 45 + 2 ^ 42 + 2 ^ 30 + 2 ^ 22 + 20) (tupTag 5 (tupCons h (tupCons h' (tupCons g (tupCons g' tupNil))))) ?_)
    (by simp only [vaultPort, port, stepFee]; omega)
  rintro _ ⟨_, _, rfl, ⟨rfl, t⟩, _, _, rfl, u0, _, _, rfl, u1, _, _, rfl, u2, _, _, rfl, u3, rfl⟩
  exact ⟨⟨_, _, _, _, rfl, u0, u1, u2, u3⟩, by simp [Val.fst, Linking.Vault.isOra], by
    have := link_size u0; have := common_size u1; have := priv_size u2; have := u3.1.2; simp only [Val.size, Nat.size_zero] at *; omega⟩
theorem wOwed (h : Ev E v l (link β) c m) (h' : Ev E v l.ctx (sized 520) c' m') : Wt E δ β φ v S (down (.owed l)) vals S
    (tagged 1 (.comp .ask (.pair (.num 11) (.pair c (.pair c' (.num 0)))))) (m + m' + 2 ^ 23 + 512 * φ.sec) := by
  refine wLe (wDown (s := 2 ^ 22 + 600) (tupTag 11 (tupCons h (tupCons h' tupNil))) ?_) (by simp only [vaultPort, port]; omega)
  rintro _ ⟨_, _, rfl, ⟨rfl, t⟩, _, _, rfl, u0, _, _, rfl, u1, rfl⟩
  exact ⟨⟨_, _, rfl, u0, u1⟩, by simp [Val.fst, Linking.Vault.isOra],
    by have := link_size u0; have := u1.2; simp only [Val.size, Nat.size_zero] at *; omega⟩
theorem wOpen {ts : List ℕ} {c₀ m₀} (h₀ : Ev E v l (link β) c₀ m₀) (h : Ev E v i cnt c m) (h' : Ev E v ts (fits (16 * β) (many (sized 9) β)) c' m')
    (g : Ev E v y (sized β) d n) : Wt E δ β φ v S (down (.fastSign l i ts y)) (waved ts) S
      (tagged 1 (.comp .ask (.pair (.num 9) (.pair c₀ (.pair (.pair (.num 7) (.pair c (.pair c' (.pair d (.num 0))))) (.num 0))))))
      (m₀ + m + m' + n + 17 * β + 2 ^ 23 + φ.move) := by
  refine wLe (wDown (s := 17 * β + 2 ^ 22 + 340) (tupTag 9 (tupCons h₀ (tupCons (tupTag 7 (tupCons h (tupCons h' (tupCons g tupNil)))) tupNil))) ?_)
    (by simp only [vaultPort, port]; omega)
  rintro _ ⟨_, _, rfl, ⟨rfl, t⟩, _, _, rfl, u, _, _, rfl, ⟨_, _, rfl, ⟨rfl, t'⟩, _, _, rfl, u0, _, _, rfl, u1, _, _, rfl, u2, rfl⟩, rfl⟩
  exact ⟨⟨_, _, rfl, u, _, _, _, rfl, u0, u1, u2⟩, by simp [Val.fst, Linking.Vault.isOra], by
    have := link_size u; have := u0.2; have := u1.2; have := u2.2; simp only [Val.size, Nat.size_zero] at *; omega⟩
theorem wStop (h : Ev E v l (link β) c m) : Wt E δ β φ v S (down (.abort l)) (maybe (sized (α := Bytes) (2 ^ 18))) S
    (tagged 1 (.comp .ask (.pair (.num 6) c))) (m + 2 ^ 23 + φ.move) := by
  refine wLe (wDown (s := 2 ^ 22 + 8) ((evTag 6).two h) ?_) (by simp only [show Nat.size 6 = 3 by decide, vaultPort, port]; omega)
  rintro _ ⟨_, _, rfl, rfl, u⟩
  exact ⟨⟨rfl, u⟩, by simp [Val.fst, Linking.Vault.isOra], by have := link_size u; simp only [Val.size, show Nat.size 6 = 3 by decide]; omega⟩
theorem wAudit {x : Message G} (h : Ev E v l (link β) c m) (h' : Ev E v x body c' m') : Wt E δ β φ v S (down (.audit l x)) (sized (α := Bytes) (2 ^ 18)) S
    (tagged 1 (.comp .ask (.pair (.num 7) (.pair c c')))) (m + m' + (2 ^ 41 + 2 ^ 24) + φ.show) := by
  refine wLe (wDown (s := 2 ^ 41 + 2 ^ 23) ((evTag 7).two (h.two h')) ?_)
    (by simp only [show Nat.size 7 = 3 by decide, vaultPort, port]; omega)
  rintro _ ⟨_, _, rfl, rfl, _, _, rfl, u, u'⟩
  exact ⟨⟨rfl, u, u'⟩, by simp [Val.fst, Linking.Vault.isOra], by
    have := link_size u; have := body_size u'; simp only [Val.size, show Nat.size 7 = 3 by decide]; omega⟩
end MoulinHelped.Counted.Programs.Wire
