import ExactSeeds.SlotRuns.Witness.Addresses
/-! # Honest runs on few sharings

An honest coordinator whose request passes the test on addresses meets no refusal. So its whole run against parties that hold only the
sharings that the run needs is the run of the claims on signing. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness.Few
open Classical Finset Function Common Engine
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule}

/-- Each call of the program is good. -/
def All {Q α : Type} {R : Q → Type} (good : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, All good (k b)
  | .ask x k => good x ∧ ∀ r, All good (k r)
section
variable {Q α β : Type} {R : Q → Type} {good : Q → Prop}
theorem All.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : All good p) (k : ∀ a, All good (f a)) : All good (p >>= f) := by
  induction p with
  | ret a => exact k a
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem All.map {p : Prog Q R α} (f : α → β) (h : All good p) : All good (f <$> p) := All.bind (f := fun a => pure (f a)) h fun _ => trivial
theorem All.each : ∀ {n : ℕ} {f : Fin n → Prog Q R α}, (∀ i, All good (f i)) → All good (each n f)
  | 0, _, _ => trivial
  | _ + 1, _, h => All.bind (h 0) fun _ => All.bind (All.each fun i => h i.succ) fun _ => trivial
end

variable (H : Bytes → Out) (E : Rho → Mat) (key gives : G.Sharings)
/-- The call names no batch, and starts only requests that pass the test. -/
def good (books : G.Ledger) : ((World.plain H E).Q ⊕ G.Hash) ⊕ G.Ask ρ → Prop
  | .inr (.plain (.name _)) => False
  | .inr (.start _ r l) => Fitting (ρ := ρ) key books r l
  | _ => True
/-- The handler of a program that plays the refusals. -/
def hdl : (x : ((World.plain H E).Q ⊕ G.Hash) ⊕ G.Addressed ρ) → G.Ledger →
    G.Caller ρ (.plain H E) (Two (Two (World.plain H E).R Hash.Ans) (fun _ => G.Answer ρ) x × G.Ledger) :=
  let go := call (R := Two (Two (World.plain H E).R (Hash.Ans (G := G))) fun _ => G.Answer ρ)
  fun
    | .inl z, books => (·, books) <$> go (.inl z)
    | .inr z, books => let (z, books) := passOn key books z
      z.elim (pure (.refused, books)) fun z => (·, books) <$> go (.inr z)
theorem refusing_eq {α : Type} (B : G.Addresser ρ (.plain H E) α) : Engine.refusing ρ _ key B = Prod.fst <$> B.serve (hdl H E key) [] := by
  unfold Engine.refusing
  refine congrArg (fun h => Prod.fst <$> B.serve h []) (funext₂ fun x b => ?_)
  rcases x with z | z <;> rfl
variable {H E key}
theorem one {books : G.Ledger} {x} (h : good (ρ := ρ) H E key books x) :
    (addressed (.plain H E) gives (call x)).serve (hdl H E key) books = (·, books) <$> call x := by
  rcases x with z | x
  · simp only [addressed, via_call, serve_call, hdl]
  · cases x
    case plain y => cases y <;> first | exact h.elim | simp only [addressed, via_call, serve_call, hdl, passOn, Option.elim]
    case start i r l => simp only [addressed, via_call, serve_call, hdl, passOn, if_pos (show Fitting (ρ := ρ) key books r l from h), Option.elim]
    all_goals simp only [addressed, via_call, serve_call, hdl, passOn, Option.elim]
theorem addressed_bind {α β : Type} (p : G.Caller ρ (.plain H E) α) (f : α → G.Caller ρ (.plain H E) β) :
    addressed _ gives (p >>= f) = addressed _ gives p >>= fun a => addressed _ gives (f a) := by
  simp only [addressed, via_bind]
theorem quiet {books : G.Ledger} {α : Type} {p : G.Caller ρ (.plain H E) α} (h : All (good H E key books) p) :
    (addressed (.plain H E) gives p).serve (hdl H E key) books = (·, books) <$> p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b (h b))
  | ask x k ih =>
    change (addressed _ gives (call x >>= k)).serve _ _ = _ <$> (call x >>= k)
    rw [addressed_bind, serve_seq, one gives h.1, bind_map_left, map_bind]
    exact congrArg _ (funext fun r => ih r (h.2 r))
theorem named {books : G.Ledger} (q) : (addressed (.plain H E) gives (ask (ρ := ρ) H E (.plain (.name q)))).serve (hdl H E key) books =
    (·, books ++ [(q, gives)]) <$> ask H E (.plain (.name q)) := by
  simp only [addressed, ask, via_call, serve_call, hdl, passOn, Option.elim]

variable {C : Finset G.H} {pk : Online.Key} {known : G.Streams} {points : G.H → G.Wires} {books : G.Ledger}
theorem all_ask {x : G.Ask ρ} (h : good H E key books (.inr x)) : All (good H E key books) (ask H E x) := ⟨h, fun _ => trivial⟩
theorem all_toAll {S} {x : G.H → G.Ask ρ} (h : ∀ j, good H E key books (.inr (x j))) : All (good H E key books) (toAll H E C S x) :=
  All.each fun j => by
    split_ifs
    exacts [all_ask (h j), trivial]
theorem all_rounds (n : ℕ) : ∀ left u y, All (good (ρ := ρ) H E key books) (rounds H E C pk known points n left u y)
  | 0, _, _ => trivial
  | left + 1, u, y => by
    unfold rounds
    split
    · trivial
    · trivial
    · refine All.bind (all_toAll fun _ => trivial) fun _ => ?_
      rw [ExactSeeds.Proof.challenges_eq Γ pk (fun _ => rfl)]
      exact All.bind (p := pure _) trivial fun _ => All.bind ⟨trivial, fun _ => trivial⟩ fun _ => all_rounds n left _ _
theorem all_run {m r l n} (fit : Fitting (ρ := ρ) key books r l) : All (good (ρ := ρ) H E key books) (run H E C pk known points m r l n) := by
  unfold run
  refine All.bind (all_toAll fun _ => fit) fun _ => All.bind ⟨trivial, fun _ => trivial⟩ fun _ => ?_
  dsimp only
  split_ifs
  · exact All.bind (all_toAll fun _ => trivial) fun _ => all_rounds ..
  · exact All.bind (p := pure _) trivial fun _ => all_rounds ..
/-- The honest coordinator, if its request passes the test, is not changed by the refusals. -/
theorem sign_addressed (x : Completes.Session Γ ρ) (l : G.Plan) (k g : ℕ) (fit : Fitting (ρ := ρ) key [(x.first k g, gives)] (x.request k g) l) :
    Engine.refusing ρ _ key (addressed _ gives (sign H E C pk known points x l k g)) = sign H E C pk known points x l k g := by
  obtain ⟨rest, e, h⟩ : ∃ rest : G.Answer ρ → Driver H E G ρ (Option Sig), sign H E C pk known points x l k g =
      (ask H E (.fix known points) >>= fun _ => toAll H E C x.S (fun j => .plain (.approve j x.msg)) >>= fun _ =>
        ask H E (.plain (.name (x.first k g))) >>= rest) ∧ ∀ a, All (good H E key [(x.first k g, gives)]) (rest a) := by
    refine ⟨_, by simp only [sign, opening, batch, map_bind, bind_assoc]; rfl, fun _ => ?_⟩
    refine All.bind (all_toAll fun _ => trivial) fun _ => All.bind (all_ask trivial) fun o => All.bind ?_ fun _ => ((all_run fit).map _).map _
    split
    · exact All.bind (all_ask trivial) fun _ => All.bind (all_toAll fun _ => trivial) fun _ => trivial
    · trivial
  rw [refusing_eq, e]
  simp only [addressed_bind, serve_seq, quiet gives (books := []) (all_ask (x := .fix known points) trivial),
    quiet gives (books := []) (all_toAll (C := C) (S := x.S) (x := fun j => .plain (.approve j x.msg)) fun _ => trivial), named, bind_map_left, List.nil_append,
    quiet gives (h _), map_bind, Functor.map_map]
  simp
/-- **A whole honest run on few sharings.** In the game with addresses, on the sharings that it needs alone, a run of one attempt is the run
against parties with all sharings. -/
theorem signs_on_few {k₀} (F : G.Fits C k₀) (cap junk) (a : Rho × Mat) (s : Pair) (x : Completes.Session Γ ρ) (l : G.Plan) :
    let few := needed ρ [x.first 1 1] (x.request 1 1) l
    onAddresses ρ (.plain H E) C cap few junk a s (addressed _ few (sign H E C (a, image a.2 s) known points x l 1 1)) =
      G.onShares ρ _ C cap a s (sign H E C (a, image a.2 s) known points x l 1 1) := by
  intro few
  rw [Proof.Addr.onAddresses_eq E F, sign_addressed few x l 1 1 (fits_needed l rfl rfl rfl)]

/-- The refusals keep the count of all asks. -/
theorem refusing_asks {W : World} {α : Type} {B : G.Addresser ρ W α} {n : ℕ} (h : B.Calls Sum.isRight n) :
    (Engine.refusing ρ W key B).Calls Sum.isRight n := by
  refine ((Prog.Calls.serve (k := 1) ?_ h _).mono (Nat.one_mul n).le).map
  rintro (z | z) books
  · exact ((Prog.Calls.call _).mono (by simp)).map
  · dsimp only
    cases e : (passOn key books z).1 with
    | none => trivial
    | some x => exact ((Prog.Calls.call _).mono (by simp)).map
end ExactSeeds.SlotRuns.Witness.Few
