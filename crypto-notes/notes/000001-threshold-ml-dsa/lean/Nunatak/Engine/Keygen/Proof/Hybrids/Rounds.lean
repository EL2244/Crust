import Nunatak.Engine.Keygen.Proof.Hybrids.Late
import Nunatak.Engine.Keygen.Statement.Game
/-! # The first three rounds under a host

Rounds 0 and 1 call only ML-KEM, whose answers are values, so their results are values. Round 2 forms the shared secrets,
asks SHA3-512 for the run's name, derives the two pair keys, and goes on with `tail₂`. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Hybrids
open Classical Function Common Nunatak.Protocol
variable {G : FieldQ} {κ : Kem} {α β σ Q : Type} {R : Q → Type}

section Values
variable (ans : (x : PCall G κ) → σ → Prog Q R (x.Reply × σ))
theorem serve_opt_seq (p : PProg G κ α) (f : α → PProg G κ β) (T : σ) :
    (p >>= f).run.serve ans T = p.run.serve ans T >>= fun o => o.1.elim (pure (none, o.2)) fun a => (f a).run.serve ans o.2 := by
  simp only [OptionT.run_bind, Option.elimM, serve_seq]
  congr 1; funext o
  cases o.1 <;> rfl
theorem serve_kem (x : PCall G κ) (T : σ) : (kem x).run.serve ans T = (fun o => (some o.1, o.2)) <$> ans x T := by
  show (call x >>= fun a => pure (some a) : Prog _ PCall.Reply _).serve ans T = _
  simp only [serve_seq, serve_call, serve_pure]
  rfl
theorem serve_ask (x : Call G κ) (T : σ) : (ask x).run.serve ans T = (fun o => (some o.1, o.2)) <$> ans (.oracle x) T :=
  serve_kem ans (.oracle x) T
/-- Under the host, the program gives the value `o` and keeps the state. -/
def Gives (p : PProg G κ α) (o : Option α) : Prop := ∀ T, p.run.serve ans T = pure (o, T)
variable {ans}
theorem Gives.pure (a : α) : Gives ans (Pure.pure a) (some a) := fun _ => rfl
theorem Gives.fail : Gives ans (failure : PProg G κ α) none := fun _ => rfl
theorem Gives.seq {p : PProg G κ α} {f : α → PProg G κ β} {o : Option α} {g : α → Option β} (h : Gives ans p o)
    (k : ∀ a, o = some a → Gives ans (f a) (g a)) : Gives ans (p >>= f) (o.bind g) := fun T => by
  rw [serve_opt_seq, h, pure_bind]
  cases o with
  | none => rfl
  | some a => exact k a rfl T
theorem Gives.need (b : Prop) : Gives ans (need b) (if b then some () else none) := by
  unfold Keygen.need; split
  exacts [.pure _, .fail]
theorem Gives.need₂ {a b e : Prop} [Decidable e] (he : e ↔ a ∧ b) {p : PProg G κ α} {o : Option α} (h : Gives ans p o) :
    Gives ans (Keygen.need a >>= fun _ => Keygen.need b >>= fun _ => p) (if e then o else none) := by
  unfold Keygen.need
  by_cases x : a
  · by_cases y : b
    · rwa [if_pos x, if_pos y, if_pos (he.2 ⟨x, y⟩), pure_bind, pure_bind]
    · rw [if_pos x, if_neg y, if_neg fun z => y (he.1 z).2, pure_bind]; exact .fail
  · rw [if_neg x, if_neg fun z => x (he.1 z).1]; exact .fail
theorem Gives.map {p : PProg G κ α} {o : Option α} (f : α → β) (h : Gives ans p o) :
    Gives ans (p >>= fun a => Pure.pure (f a)) (o.map f) := by
  rw [Option.map_eq_bind]; exact .seq h fun _ _ => .pure _
theorem Gives.kem {x : PCall G κ} {v : x.Reply} (h : ∀ T, ans x T = Pure.pure (v, T)) : Gives ans (kem x) (some v) :=
  fun T => by rw [serve_kem, h, map_pure]
theorem Gives.mapM {f : α → PProg G κ β} {g : α → Option β} (l : List α) (h : ∀ a, Gives ans (f a) (g a)) :
    Gives ans (l.mapM f) (l.mapM g) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih =>
    simp only [List.mapM_cons]
    exact .seq (h a) fun _ _ => .seq ih fun _ _ => .pure _
theorem Gives.of_eq {p : PProg G κ α} {o o' : Option α} (h : Gives ans p o) (e : o = o') : Gives ans p o' := e ▸ h

/-! ## Round 0 -/

/-- The broadcast of round 0, from the encapsulation keys `kp`. -/
def hello₀ (st : PState G κ) (kp : Party → κ.EK) : Hello κ := (st.fresh, ((List.finRange 3).filter (st.me < ·)).map kp)
/-- The messages and the state after round 0, with the broadcast `h`. -/
def out₀ (st : PState G κ) (h : Hello κ) : Outbox G κ × PState G κ :=
  (fun j => if j = st.me then none else some (.hello h), { st with stage := 1, heard₀ := update st.heard₀ st.me (some h) })
theorem gives_round₀ (st : PState G κ) {kp : Party → κ.EK} (h : ∀ j T, ans (.keypair j) T = pure (kp j, T)) :
    Gives ans st.round₀ (some (out₀ st (hello₀ st kp))) := by
  refine (Gives.seq (Gives.mapM (g := fun j => some (kp j)) _ fun j => Gives.kem (h j)) fun _ _ => Gives.pure _).of_eq ?_
  have e (l : List Party) : l.mapM (fun j => some (kp j)) = some (l.map kp) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.mapM_cons, ih]
  rw [e]; rfl
theorem ekFor_hello₀ (st : PState G κ) (kp : Party → κ.EK) {j : Party} (h : st.me < j) :
    PState.ekFor (hello₀ st kp) j st.me = some (kp j) := by
  unfold PState.ekFor hello₀
  generalize st.me = i at *
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-! ## Round 1 -/

/-- The broadcasts of round 0 that the party holds in round 1. -/
def heard (st : PState G κ) (inbox : Outbox G κ) : Party → Option (Hello κ) := fun j =>
  if j = st.me then st.heard₀ j else match inbox j with | some (.hello h) => some h | _ => none
/-- The party takes its input of round 1. -/
def Takes₁ (st : PState G κ) (inbox : Outbox G κ) : Prop :=
  (∀ j, j ≠ st.me → ((inbox j).isSome ↔ j ∈ st.others)) ∧ ∀ j, ∃ h, heard st inbox j = some h ∧ h.2.length = 2 - (j : ℕ)
/-- The ciphertexts of round 1, from the encapsulations `enc`, if the party takes its input. -/
def cts₁ (st : PState G κ) (inbox : Outbox G κ) (enc : Party → κ.EK → κ.CT) : Option (Cts κ) :=
  if Takes₁ st inbox then
    ((List.finRange 3).filter (· < st.me)).mapM fun j => ((heard st inbox j).bind (PState.ekFor · st.me j)).map (enc j)
  else none
/-- The messages and the state after round 1, with the ciphertexts `cs`. -/
def out₁ (st : PState G κ) (inbox : Outbox G κ) (cs : Cts κ) : Outbox G κ × PState G κ :=
  (fun j => if j = st.me then none else some (.cts cs),
    { st with stage := 2, heard₀ := heard st inbox, heard₁ := update st.heard₁ st.me (some cs) })
theorem gives_round₁ (st : PState G κ) (inbox : Outbox G κ) {en : Party → κ.EK → κ.CT × Str32}
    (h : ∀ j ek T, ans (.encaps j ek) T = pure (en j ek, T)) :
    Gives ans (st.round₁ inbox) ((cts₁ st inbox fun j ek => (en j ek).1).map (out₁ st inbox)) := by
  refine (Gives.need₂ (e := Takes₁ st inbox) Iff.rfl (Gives.map (out₁ st inbox)
    (Gives.mapM (g := fun j => ((heard st inbox j).bind (PState.ekFor · st.me j)).map fun ek => (en j ek).1) _
      fun j => ?_))).of_eq ?_
  · show Gives ans (match (heard st inbox j).bind (PState.ekFor · st.me j) with
      | some ek => (do pure (← kem (.encaps j ek)).1) | _ => failure) _
    cases (heard st inbox j).bind (PState.ekFor · st.me j) with
    | none => exact .fail
    | some ek => exact .map Prod.fst (.kem (h j ek))
  · unfold cts₁
    split <;> rfl
theorem cts₁_congr (st : PState G κ) (inbox : Outbox G κ) {enc enc' : Party → κ.EK → κ.CT}
    (h : ∀ j ek, j < st.me → (heard st inbox j).bind (PState.ekFor · st.me j) = some ek → enc j ek = enc' j ek) :
    cts₁ st inbox enc = cts₁ st inbox enc' := by
  unfold cts₁
  split
  · have e (l : List Party) (hl : ∀ j ∈ l, j < st.me) :
        (l.mapM fun j => ((heard st inbox j).bind (PState.ekFor · st.me j)).map (enc j)) =
          l.mapM fun j => ((heard st inbox j).bind (PState.ekFor · st.me j)).map (enc' j) := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.mapM_cons, List.mapM_cons, ih fun j hj => hl j (List.mem_cons_of_mem _ hj)]
        congr 1
        cases e : (heard st inbox a).bind (PState.ekFor · st.me a) with
        | none => rfl
        | some ek => rw [Option.map_some, Option.map_some, h a ek (hl a List.mem_cons_self) e]
    exact e _ fun j hj => by simpa using hj
  · rfl
theorem cts₁_get {st : PState G κ} {inbox : Outbox G κ} {enc : Party → κ.EK → κ.CT} {cs : Cts κ}
    (h : cts₁ st inbox enc = some cs) {j : Party} (hj : j < st.me) :
    ∃ ek, (heard st inbox j).bind (PState.ekFor · st.me j) = some ek ∧ cs[(j : ℕ)]? = some (enc j ek) := by
  unfold cts₁ at h
  split at h
  swap; · cases h
  have key (f : Party → Option κ.EK) (i : Party) (h : ((List.finRange 3).filter (· < i)).mapM (fun j => (f j).map (enc j)) =
      some cs) (hj : j < i) : ∃ ek, f j = some ek ∧ cs[(j : ℕ)]? = some (enc j ek) := by
    have e₁ : (List.finRange 3).filter (· < (1 : Party)) = [0] := by decide
    have e₂ : (List.finRange 3).filter (· < (2 : Party)) = [0, 1] := by decide
    have c : (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) :=
      (by decide : ∀ i j : Party, j < i → (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1)) i j hj
    rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [e₁] at h
      cases a : f 0 <;> simp [a] at h
      subst h; exact ⟨_, rfl, rfl⟩
    all_goals
      rw [e₂] at h
      cases a : f 0 <;> cases b : f 1 <;> simp [a, b] at h
      subst h; exact ⟨_, rfl, rfl⟩
  exact key _ _ h hj

/-! ## Round 2 -/

/-- The broadcasts of round 1 that the party holds in round 2. -/
def heardCts (st : PState G κ) (inbox : Outbox G κ) : Party → Option (Cts κ) := fun j =>
  if j = st.me then st.heard₁ j else match inbox j with | some (.cts c) => some c | _ => none
/-- The party takes its input of round 2. -/
def Takes₂ (st : PState G κ) (inbox : Outbox G κ) : Prop :=
  (∀ j, j ≠ st.me → ((inbox j).isSome ↔ j ∈ st.others)) ∧ ∀ j, ∃ c, heardCts st inbox j = some c ∧ c.length = (j : ℕ)
/-- The call of SHA3-512 for the run's name. -/
abbrev shaCall (st : PState G κ) (inbox : Outbox G κ) : Call G κ :=
  .sha st.roles (fun j => (st.heard₀ j).getD default) (fun j => (heardCts st inbox j).getD default)
/-- The state once the run's name and the pair keys are formed. -/
def state₂ (st : PState G κ) (inbox : Outbox G κ) (sid : Str64) (keys : Party → Str32) : PState G κ :=
  { st with stage := 3, heard₁ := heardCts st inbox, sid := sid, keys := keys }
theorem serve_round₂ (st : PState G κ) (inbox : Outbox G κ) {o₁ o₂ : Option Str32} {j₁ j₂ : Party}
    (e₁ : st.me + 1 = j₁) (e₂ : st.me + 2 = j₂) (h₁ : Gives ans (st.shared (heardCts st inbox) j₁) o₁)
    (h₂ : Gives ans (st.shared (heardCts st inbox) j₂) o₂) (T : σ) :
    (st.round₂ inbox).run.serve ans T =
      (if Takes₂ st inbox then o₁.bind fun a => o₂.map (a, ·) else none).elim (pure (none, T)) fun ss =>
        ans (.oracle (shaCall st inbox)) T >>= fun a => ans (.derive (third st.me j₁) ss.1 a.1) a.2 >>= fun b =>
          ans (.derive (third st.me j₂) ss.2 a.1) b.2 >>= fun d =>
            (tail₂ (state₂ st inbox a.1 fun p =>
              if p = third st.me j₁ then b.1 else if p = third st.me j₂ then d.1 else 0)).run.serve ans d.2 := by
  subst e₁ e₂
  have e : st.round₂ inbox = (do
      let ss ← (do
        need (∀ j, j ≠ st.me → ((inbox j).isSome ↔ j ∈ st.others))
        need (∀ j, ∃ c, heardCts st inbox j = some c ∧ c.length = (j : ℕ))
        let a ← st.shared (heardCts st inbox) (st.me + 1)
        let b ← st.shared (heardCts st inbox) (st.me + 2)
        pure (a, b))
      let sid ← ask (shaCall st inbox)
      let k₁ ← kem (.derive (third st.me (st.me + 1)) ss.1 sid)
      let k₂ ← kem (.derive (third st.me (st.me + 2)) ss.2 sid)
      tail₂ (state₂ st inbox sid fun p =>
        if p = third st.me (st.me + 1) then k₁ else if p = third st.me (st.me + 2) then k₂ else 0)) := by
    simp only [bind_assoc, pure_bind]; rfl
  have g : Gives ans (do
        need (∀ j, j ≠ st.me → ((inbox j).isSome ↔ j ∈ st.others))
        need (∀ j, ∃ c, heardCts st inbox j = some c ∧ c.length = (j : ℕ))
        let a ← st.shared (heardCts st inbox) (st.me + 1)
        let b ← st.shared (heardCts st inbox) (st.me + 2)
        pure (a, b)) (if Takes₂ st inbox then o₁.bind fun a => o₂.map (a, ·) else none) := by
    exact Gives.need₂ (e := Takes₂ st inbox) Iff.rfl (Gives.seq h₁ fun _ _ => Gives.map _ h₂)
  rw [e, serve_opt_seq, g, pure_bind]
  congr 1
/-- The secret shared with party `j`, from the decapsulation `dec` and the encapsulation `enc`. -/
def sharedOf (st : PState G κ) (cs : Party → Option (Cts κ)) (j : Party) (dec : κ.CT → Str32) (enc : κ.EK → Str32) :
    Option Str32 :=
  if st.me < j then ((cs j).bind (·[(st.me : ℕ)]?)).map dec else ((st.heard₀ j).bind (PState.ekFor · st.me j)).map enc
theorem gives_shared (st : PState G κ) (cs : Party → Option (Cts κ)) (j : Party) {dec : κ.CT → Str32}
    {en : κ.EK → κ.CT × Str32}
    (hd : ∀ ct T, st.me < j → (cs j).bind (·[(st.me : ℕ)]?) = some ct → ans (.decaps j ct) T = pure (dec ct, T))
    (he : ∀ ek T, ans (.encaps j ek) T = pure (en ek, T)) :
    Gives ans (st.shared cs j) (sharedOf st cs j dec fun ek => (en ek).2) := by
  unfold PState.shared sharedOf
  split
  · rename_i lt
    cases e : (cs j).bind (·[(st.me : ℕ)]?) with
    | none => exact .fail
    | some ct => exact .kem fun T => hd ct T lt e
  · cases (st.heard₀ j).bind (PState.ekFor · st.me j) with
    | none => exact .fail
    | some ek => exact .map Prod.snd (.kem (he ek))
end Values

/-! ## The steps under the game's answers -/
variable {Yb X : Type} {RX : X → Type} [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G) (c : Party)

/-- The encapsulation key of party `i` for party `j` under the mode. -/
def kp (m : Mode G κ Yb X RX) (r : Run G κ Yb) (i j : Party) : κ.EK := match m.kem with
  | .planted ek .. => if third i j = c then ek else (κ.keygen (r.coins i j)).1
  | _ => (κ.keygen (r.coins i j)).1
/-- The encapsulation of party `i` for party `j` under the mode. -/
def en (m : Mode G κ Yb X RX) (r : Run G κ Yb) (i j : Party) (ek : κ.EK) : κ.CT × Str32 :=
  if third i j = c then (match m.kem with
    | .real => κ.encaps ek (r.coins i j)
    | .agreed => κ.encaps ek (r.coins i j)
    | .planted _ ct K _ => (ct, K)
    | .uniform => ((κ.encaps ek (r.coins i j)).1, r.key)) else κ.encaps ek (r.coins i j)
/-- The secret that an honest party shares with the corrupt one, from its coin, if it goes on to form its pair keys. -/
def other₂ (st : PState G κ) (inbox : Outbox G κ) (coin : κ.Coins) : Option Str32 :=
  if Takes₂ st inbox ∧ (sharedOf st (heardCts st inbox) (third st.me c) (fun _ => 0) fun _ => 0).isSome then
    sharedOf st (heardCts st inbox) c (κ.decaps (κ.keygen coin).2) fun ek => (κ.encaps ek coin).2
  else none
/-- The pair keys of honest party `i`: `kc` with the other honest party, and `ko` with the corrupt one. -/
def keys₂ (i : Party) (kc ko : Str32) : Party → Str32 := fun p => if p = c then kc else if p = third i c then ko else 0
/-- The answers to a step from round 3 on, with the pair keys `K` and the run's name `s`. -/
def lateAns (m : Mode G κ Yb X RX) (r : Run G κ Yb) (i : Party) (K : Party → Str32) (s : Str64) (x : PCall G κ)
    (T : Tables G Yb) : GProg G κ X RX (x.Reply × Tables G Yb) := (renCall K s x).serve (answer F c m r i) T

variable (m : Mode G κ Yb X RX) (r : Run G κ Yb) (i : Party) (st : PState G κ) (ext : Over) (A : Rho → Mat)
  (inbox : Outbox G κ) (T : Tables G Yb)
theorem answer_oracle (x : Call G κ) : answer F c m r i (.oracle x) T = (·, T) <$> oracle x := rfl
theorem step_zero (h : st.stage = 0) :
    (st.step ext A inbox).run.serve (answer F c m r i) T = pure (some (out₀ st (hello₀ st (kp c m r i))), T) := by
  unfold PState.step; rw [h]
  exact gives_round₀ st (fun _ _ => rfl) T
theorem step_one (h : st.stage = 1) : (st.step ext A inbox).run.serve (answer F c m r i) T =
    pure ((cts₁ st inbox fun j ek => (en c m r i j ek).1).map (out₁ st inbox), T) := by
  unfold PState.step; rw [h]
  exact gives_round₁ st inbox (fun _ _ _ => rfl) T
theorem step_two (h : st.stage = 2) (hme : st.me = i) (hi : i ≠ c) (K : Str32)
    (hd : ∀ ct T, i < third i c → (heardCts st inbox (third i c)).bind (·[(i : ℕ)]?) = some ct →
      answer F c m r i (.decaps (third i c) ct) T = pure (K, T))
    (he : ∀ ek, ¬ i < third i c → (st.heard₀ (third i c)).bind (PState.ekFor · i (third i c)) = some ek →
      (en c m r i (third i c) ek).2 = K) :
    (st.step ext A inbox).run.serve (answer F c m r i) T =
      (other₂ c st inbox (r.coins i c)).elim (pure (none, T)) fun so => oracle (shaCall st inbox) >>= fun sid =>
        answer F c m r i (.derive c K sid) T >>= fun b =>
          (tail₂ (state₂ st inbox sid (keys₂ c i b.1 (F so (.inr sid)).2.pair))).run.serve (answer F c m r i) b.2 := by
  subst hme
  have n₁ : third st.me c ≠ c := (by decide : ∀ i c : Party, i ≠ c → third i c ≠ c) _ _ hi
  have n₂ : third st.me (third st.me c) = c := (by decide : ∀ i c : Party, third i (third i c) = c) _ _
  have gc : Gives (answer F c m r st.me) (st.shared (heardCts st inbox) c)
      (sharedOf st (heardCts st inbox) c (κ.decaps (κ.keygen (r.coins st.me c)).2) fun ek => (κ.encaps ek (r.coins st.me c)).2) :=
    gives_shared st _ c (en := fun ek => κ.encaps ek (r.coins st.me c))
      (fun ct T _ _ => by simp only [answer, if_neg n₁, map_pure]) fun ek T => by simp only [answer, if_neg n₁]
  have gh : Gives (answer F c m r st.me) (st.shared (heardCts st inbox) (third st.me c))
      ((sharedOf st (heardCts st inbox) (third st.me c) (fun _ => 0) fun _ => 0).map fun _ => K) := by
    refine (gives_shared st _ _ (dec := fun _ => K) (en := en c m r st.me (third st.me c)) hd fun _ _ => rfl).of_eq ?_
    unfold sharedOf
    split
    · rw [Option.map_map]; rfl
    · rename_i lt
      cases e : (st.heard₀ (third st.me c)).bind (PState.ekFor · st.me (third st.me c)) with
      | none => rfl
      | some ek => rw [Option.map_some, he ek lt e]; rfl
  have dv (ss : Str32) (s : Str64) (T : Tables G Yb) :
      answer F c m r st.me (.derive (third st.me c) ss s) T = pure ((F ss (.inr s)).2.pair, T) := by
    simp only [answer, if_neg n₁]
  unfold PState.step other₂; rw [h]
  rcases (by decide : ∀ i c : Party, i ≠ c → (i + 1 = c ∧ i + 2 = third i c) ∨ (i + 1 = third i c ∧ i + 2 = c)) _ _ hi with
    ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · refine (serve_round₂ st inbox e₁ e₂ gc gh T).trans ?_
    rw [n₂]
    by_cases t : Takes₂ st inbox
    · cases sharedOf st (heardCts st inbox) (third st.me c) (fun _ => 0) fun _ => 0 <;>
      cases sharedOf st (heardCts st inbox) c (κ.decaps (κ.keygen (r.coins st.me c)).2) fun ek => (κ.encaps ek (r.coins st.me c)).2 <;>
      simp only [t, if_true, true_and, Option.isSome_some, Option.isSome_none, Option.bind_none, Option.bind_some,
        Option.map_none, Option.map_some, Option.elim_none, Option.elim_some, Bool.false_eq_true, if_false]
      simp only [dv, pure_bind, answer_oracle, bind_map_left]
      refine bind_congr fun sid => bind_congr fun b => ?_
      congr 4
      funext p
      by_cases a : p = c
      · simp only [keys₂, a, if_true, if_neg n₁.symm]
      · simp only [keys₂, a, if_false]
    · simp only [t, if_false, false_and, Option.elim_none]
  · refine (serve_round₂ st inbox e₁ e₂ gh gc T).trans ?_
    rw [n₂]
    by_cases t : Takes₂ st inbox
    · cases sharedOf st (heardCts st inbox) (third st.me c) (fun _ => 0) fun _ => 0 <;>
      cases sharedOf st (heardCts st inbox) c (κ.decaps (κ.keygen (r.coins st.me c)).2) fun ek => (κ.encaps ek (r.coins st.me c)).2 <;>
      simp only [t, if_true, true_and, Option.isSome_some, Option.isSome_none, Option.bind_none, Option.bind_some,
        Option.map_none, Option.map_some, Option.elim_none, Option.elim_some, Bool.false_eq_true, if_false]
      simp only [dv, pure_bind, answer_oracle, bind_map_left]
      rfl
    · simp only [t, if_false, false_and, Option.elim_none]
theorem step_late (h : 3 ≤ st.stage) (K : Party → Str32) :
    ((rekey st K).step ext A inbox).run.serve (answer F c m r i) T =
      (fun o => (o.1.map (settle (rekey st K)), o.2)) <$> (st.step ext A inbox).run.serve (lateAns F c m r i K st.sid) T := by
  rw [late st h, serve_map, serve_via]; rfl
theorem tail_late (K : Party → Str32) : (tail₂ (rekey st K)).run.serve (answer F c m r i) T =
      (fun o => (o.1.map (settle (rekey st K)), o.2)) <$> (tail₂ st).run.serve (lateAns F c m r i K st.sid) T := by
  rw [late_tail st, serve_map, serve_via]; rfl
theorem step_late₀ (h : 3 ≤ st.stage) : (st.step ext A inbox).run.serve (answer F c m r i) T =
    (fun o => (o.1.map (settle st), o.2)) <$> (st.step ext A inbox).run.serve (lateAns F c m r i st.keys st.sid) T :=
  step_late F c m r i st ext A inbox T h st.keys
theorem tail_late₀ : (tail₂ st).run.serve (answer F c m r i) T =
    (fun o => (o.1.map (settle st), o.2)) <$> (tail₂ st).run.serve (lateAns F c m r i st.keys st.sid) T :=
  tail_late F c m r i st T st.keys

end Nunatak.Engine.Keygen.Hybrids
