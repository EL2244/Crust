import Rime.Estimates.Repair.Proof.KeyGeneration.ShellEufPlan
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellEufShape
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type} {n m n' m' w : ℕ} {C' : PieceSet G} {ld : Party G}

def hostCell : Sg G ⊕ Ora T ⊕ Cell G → Bool | .inr (.inr (.seed _ .host)) => true | _ => false
structure Cnt (p : Full T α) (n m : ℕ) : Prop where
  (all : Law.Calls (fun _ => true) p n) (host : Law.Calls hostCell p 0) (sign : Law.Calls (onBelow fun _ => true) p m)
theorem Cnt.mono {p : Full T α} (h : Cnt p n m) (l : n ≤ n') (l' : m ≤ m') : Cnt p n' m' :=
  ⟨Law.calls_mono h.1 l, h.2, Law.calls_mono h.3 l'⟩
theorem cnt_pure (a : α) : Cnt (pure a : Full T α) n m := ⟨trivial, trivial, trivial⟩
theorem Cnt.bind {p : Full T α} {f : α → Full T β} (h : Cnt p n m) (h' : ∀ a, Cnt (f a) n' m') : Cnt (p >>= f) (n + n') (m + m') :=
  ⟨calls_add h.1 fun a => (h' a).1, calls_add (m := 0) h.2 fun a => (h' a).2, calls_add h.3 fun a => (h' a).3⟩
theorem Cnt.map {p : Full T α} (f : α → β) (h : Cnt p n m) : Cnt (f <$> p) n m := h.bind (n' := 0) (m' := 0) fun _ => cnt_pure _
def Ok (p : X T α) (n : ℕ) : Prop := Law.Calls (fun _ => true) p n ∧ Law.Calls (!safe ·) p 0
theorem plain_ok {p : X T α} (h : Law.Plain safe p n) : Ok p n := ⟨plain_calls h, plain_none (fun x e => by simp [e]) h⟩
theorem Pl.ok {p : Y T α} (h : Pl p n) : Ok p.run n := plain_ok h
theorem Ok.map {p : X T α} (f : α → β) (h : Ok p n) : Ok (f <$> p) n :=
  ⟨calls_add (m := 0) h.1 fun _ => trivial, calls_add (m := 0) h.2 fun _ => trivial⟩
theorem Ok.bind {p : X T α} {f : α → X T β} (h : Ok p n) (h' : ∀ a, Ok (f a) m) : Ok (p >>= f) (n + m) :=
  ⟨calls_add h.1 fun a => (h' a).1, calls_add (m := 0) h.2 fun a => (h' a).2⟩
theorem low_via (r : (z : Ora T) → Low T z.Ans) (p : X T α) : low (p.via r) = p.via fun z => low (r z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact (Hop.via_bind ..).trans (congrArg _ (funext ih))
theorem cnt_route {p : X T α} (h : Ok p n) (r : (z : Ora T) → Low T z.Ans) (hr : ∀ z, ∃ y, ∃ e : Below T y = z.Ans,
    (safe z → hostCell (G := G) (.inr y) = false) ∧ r z = .ask y fun v => .ret (cast e v)) : Cnt (low (p.via r)) n 0 := by
  rw [low_via]
  refine ⟨Law.calls_mono (calls_via (k := 1) h.1 fun z => ?_) (by omega), calls_via (k := 1) h.2 fun z => ?_,
    Law.calls_mono (calls_via (k := 0) h.1 fun z => ?_) (by omega)⟩ <;> obtain ⟨y, e, a, b⟩ := hr z <;> rw [b]
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine ⟨?_, fun _ => trivial⟩
    cases s : safe z
    · simpa using Bool.toNat_le _
    · simp [a s]
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem cnt_base {p : X T α} (h : Ok p n) : Cnt (low (p.via base)) n 0 := cnt_route h _ fun z => ⟨.inl z, rfl, fun _ => rfl, rfl⟩
theorem cnt_priv (i : Party G) {p : X T α} (h : Ok p n) : Cnt (low (p.via (priv i))) n 0 := cnt_route h _ fun z => by
  unfold priv
  split
  · exact ⟨_, rfl, fun s => (by cases s), rfl⟩
  all_goals exact ⟨_, rfl, fun _ => rfl, rfl⟩
theorem ok_start (p : Description G) (x : Key) (i : Party G) : Ok (Repair.start (T := T) p x i).run (G.width ^ 2 + G.width + 6) := by
  have rest (pid : Dig) (r : Key) : Pl (T := T) (do
      let sigma ← H (.run x pid r); let rs ← H (.draw sigma pid .role)
      let e : FirstEntry := ⟨← H (.draw sigma pid .nonce), ← H (.coin pid i (← H (.dealDraw rs .coin))),
        ← (above i).mapM fun j => do H (.dealDigest pid i j (← dealSeeds rs i j))⟩
      pure ((.one e, .one sigma rs e) : Message G × Repair.Run G)) (G.width ^ 2 + G.width + 5) := by
    refine pl_mono (by
      simp only [dealSeeds]
      repeat' first
        | ((with_reducible refine pl_H ?_); rfl)
        | with_reducible first
          | exact pl_pure _ | exact len_above _ | exact len_sent .. | apply pl_bind | apply pl_mapM | intro _) (by nlinarith)
  exact ⟨⟨by simp, fun pid r _ => Law.calls_mono (rest pid r).ok.1 (by simp)⟩, ⟨le_rfl, fun pid r _ => (rest pid r).ok.2⟩⟩
theorem ok_request (fit : Fit T C' ld w) (g) (a : Held G) (r x l) : Ok ((T.step g a.toShare r x l).via a.answer) w :=
  ⟨Law.calls_mono (calls_via (k := 1) (fit.work ..).1 fun z => by cases z <;> first | exact calls_one _ | trivial) (by omega),
    Law.calls_mono (calls_via (k := 0) (fit.work ..).1 fun z => by
      cases z <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (by omega)⟩
theorem one_le_width (fit : Fit T C' ld w) : 1 ≤ G.width := (fit.pos.trans fit.le).trans (Nat.le_add_right ..)
theorem cnt_job (vk i) (j : Option (Job G.W.identity β)) : Cnt (Job.run (T := T) vk i j) 1 1 := by
  rcases j with _ | b | ⟨c, m, rnd, k⟩
  · exact cnt_pure _
  · exact cnt_pure _
  · simp only [Job.run]
    split_ifs
    · exact Cnt.map _ ⟨calls_one _, ⟨le_rfl, fun _ => trivial⟩, calls_one _⟩
    · exact cnt_pure _
theorem cnt_work (fit : Fit T C' ld w) (x : Call T) (s : Now T) : Cnt (work' x s) (10 * G.width ^ 2 + 403 * G.width + 54 + w) 1 := by
  have pl (x : Call T) (h : Ok (Still.answer x s.1) (10 * G.width ^ 2 + 403 * G.width + 54 + w)) :
      Cnt (low (answer₁ x s.1)) (10 * G.width ^ 2 + 403 * G.width + 54 + w) 1 := by
    unfold answer₁; split_ifs
    · exact (cnt_base h).mono le_rfl zero_le_one
    · exact (cnt_priv _ h).mono le_rfl zero_le_one
  have up {γ} {p : X T γ} {k} (h : Ok p k) (l : k ≤ 10 * G.width ^ 2 + 403 * G.width + 54 + w) :
      Ok p (10 * G.width ^ 2 + 403 * G.width + 54 + w) := ⟨Law.calls_mono h.1 l, h.2⟩
  cases x with
  | ora z => exact ⟨⟨by simp; omega, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨zero_le_one, fun _ => trivial⟩⟩
  | name p => exact (pl (.name p) ⟨trivial, trivial⟩).map _
  | start i =>
    refine (pl _ ?_).map _
    simp only [Still.answer]; split
    · split_ifs
      all_goals first | exact ⟨trivial, trivial⟩ | exact up ((ok_start ..).map _) (by nlinarith)
    · exact ⟨trivial, trivial⟩
  | recover i r =>
    refine (pl _ ?_).map _
    simp only [Still.answer]; split
    · split_ifs
      all_goals first | exact ⟨trivial, trivial⟩ | exact up ((pl_recover ..).ok.bind (m := G.width + 6) fun o => Ok.map _ (by
        cases o; exacts [(pl_opened ..).ok, ⟨trivial, trivial⟩])) (by omega)
    · exact ⟨trivial, trivial⟩
  | request n l x =>
    refine (pl _ ?_).map _
    simp only [Still.answer]; split
    · exact up ((ok_request fit ..).map _) (by omega)
    · exact ⟨trivial, trivial⟩
  | step m r =>
    simp only [work']; split
    · refine ((cnt_priv _ (pl_plan ..).ok).bind fun _ => (cnt_job ..).bind fun o => Cnt.bind (n := 3 * G.width + 3) (m := 0) (n' := 0) (m' := 0)
        ?_ fun _ => cnt_pure _).mono (by omega) le_rfl
      cases o.1; exacts [cnt_priv _ (pl_spill ..).ok, cnt_pure _]
    · exact cnt_pure _
  | spare n o q => exact (pl (.spare n o q) ⟨trivial, trivial⟩).map _
  | adopt r q l =>
    have hn : G.n ≤ G.width := by simpa [parties] using len_seats (G := G)
    refine (pl _ ?_).map _
    simp only [Still.answer]; split
    · split_ifs with hq
      · refine up ((pl_check ..).ok.bind (m := l.length + 132 * G.width + 5) fun o => ?_) ?_
        · rcases o with _ | g
          · exact ⟨trivial, trivial⟩
          · exact Ok.map _ ⟨Law.calls_mono (plain_ok (pl_install ..)).1 (by have := List.length_filterMap_le (s.1.value g.gid) l; omega),
              (plain_ok (pl_install ..)).2⟩
        · have : l.length ≤ G.width * G.width := hq.2.trans (Nat.mul_le_mul_right _ hn)
          nlinarith
      · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
  | away i x =>
    simp only [work']; split_ifs
    · exact ((cnt_priv _ (pl_away ..).ok).bind fun _ => (cnt_job ..).bind (n' := 0) (m' := 0) fun _ => cnt_pure _).mono (by omega) le_rfl
    · exact cnt_pure _
theorem cnt_refused (x : Call T) : Cnt (refused x) 1 0 := by
  cases x <;> first | exact cnt_pure _ | exact ⟨calls_one _, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩
theorem le_work (w : ℕ) : 2 * G.width + 3 + (10 * G.width ^ 2 + 403 * G.width + 54 + w) ≤ work G w := by
  have hw : w ≤ (2 * (G.n * (G.n + 1)) + 8) * (G.n * (G.n + 1) + w) :=
    (Nat.le_add_left w _).trans (Nat.le_mul_of_pos_left _ (by omega))
  unfold work; nlinarith
theorem cnt_serve (fit : Fit T C' ld w) (x : Call T) (s : Now T) : Cnt (serve x s) (work G w) 1 := by
  have := le_work (G := G) w
  unfold serve
  split_ifs
  · exact ((cnt_refused x).map _).mono (by omega) zero_le_one
  · refine ((cnt_base (pl_brought ..).ok).bind (n' := 10 * G.width ^ 2 + 403 * G.width + 54 + w) (m' := 1) fun _ => ?_).mono
      this le_rfl
    split
    · exact ((cnt_refused x).map _).mono (by omega) zero_le_one
    · exact cnt_work fit x s
theorem low_map (f : α → β) (p : Low T α) : low (f <$> p) = f <$> low p := Hop.via_map ..
theorem cnt_found (f : Forgery G) (s : Now T) : Cnt (low (found f s)) (G.width + 3) 0 := by
  unfold found
  cases s.2.forged with
  | none => exact low_map .. ▸ (cnt_base (pl_mono (pl_elim (pl_pure _) fun _ => pl_seals ..) (by omega)).ok).map _
  | some y => exact cnt_pure _
theorem calls_less {Q : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} (h : Law.Calls (fun _ => true) p n) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have := Bool.toNat_le (c x); have := h.1
    exact ⟨by simp at *; omega, fun r => Law.calls_mono (ih r (h.2 r)) (by simp; omega)⟩
theorem eufShape : EufShape := fun G T C' ld w fit => by
  have := one_le_width fit
  refine ⟨⟨fun s x o => ?_, fun _ x k o => ?_⟩, ⟨fun _ => trivial, fun x s _ _ => ?_, fun a s _ => ?_⟩,
    ⟨fun _ => trivial, fun x s _ _ => ?_, fun a s _ => ?_⟩⟩
  · exact if_pos (.inl o)
  · cases x <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | cases o
  · exact spends_of (calls_less (cnt_serve fit x s).1) (leaves_true _)
  · exact Law.calls_mono (calls_less (cnt_found a s).1) (by have := le_work (G := G) w; omega)
  · exact spends_of (cnt_serve fit x s).3 (leaves_true _)
  · exact Law.calls_mono (cnt_found a s).3 zero_le_one
end Rime.Estimates.Repair.Still.Keygen.Shell
