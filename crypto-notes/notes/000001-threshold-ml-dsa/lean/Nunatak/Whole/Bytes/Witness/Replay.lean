import Nunatak.Whole.Witness.Play
import Nunatak.Engine.Keygen.Witness.Wire
/-! # Broadcasts must be bound to their run

The games give an honest party, in rounds 0 and 1, the other honest party's broadcast of the same run. This control shows what
happens if it takes one of an earlier run. The forger knows the draws of the lower honest party in that run, as an opening
shows them, and uses its own coins of that run again. It plays both parties against the higher honest party of a new run, on
the honest parties' code of the byte game. That party keeps a share, and the forger's two states hold all three pieces of its key.

**What is left out.** The control fixes the answers of the oracles, and takes draws on which ML-KEM does not fail. It starts from a
run that holds the old broadcasts, since no ask of the game can place them there. It ends at the pieces, before a signature. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire.Witness.Replay
open Classical Function Common Nunatak.Protocol Honest Keygen.Control
variable {G : FieldQ} {κ : Kem} {Yb : Type} {L : ℕ}
section Prog
variable (C : Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Tag)
  (F : Str32 → Name → (Yb × Link L) × KRec G) (expandA : Rho → Mat)
/-- The forger plays party `p` as the protocol says, on the coins that it knows. -/
def act (p : Party) (coins : Party → κ.Coins) (st : PState G κ) (z : Travel G κ) :
    Below G κ Yb (PState G κ × (Party → Option (Msg G κ ⊕ Bytes))) := do
  let take (j : Party) : Below G κ Yb (Option (Option (Msg G κ))) :=
    if st.stage ≤ 2 then pure (some ((z j p).bind Sum.getLeft?)) else
    (arrive C nm st.roles st.sid (st.stage - 1) j p ((z j p).bind Sum.getRight?)).via (ownLink Mac F p coins st (st.stage - 1) j j)
  let a ← take (p + 1)
  let b ← take (p + 2)
  let y ← (a.bind fun a => b.map (pairUp (p + 1) p a)).elim (pure none) fun ib =>
    (st.step (fun _ => none) expandA ib).run.via (own F coins)
  y.elim (pure (st.stop, fun _ => none)) fun x => do
    let put (j : Party) := (travel C nm x.2.sid (x.1 j)).via (ownLink Mac F p coins x.2 st.stage j p)
    pure (x.2, pairUp (p + 1) p (← put (p + 1)) (← put (p + 2)))
/-- One round: a delivery to the honest party `i` alone. The forger plays `c` and the other honest party itself. -/
def attackRound (c i : Party) (cc ch : Party → κ.Coins) (s : PState G κ × PState G κ × Travel G κ) :
    Below G κ Yb (PState G κ × PState G κ × Travel G κ) := do
  let o ← call (R := Two Call.Reply Ask.Reply)
    (.inr (.deliver 0 i ((s.2.2 c i).bind Sum.getLeft?) true fun j => (s.2.2 j i).bind Sum.getRight?))
  let x ← act C nm Mac F expandA c cc s.1 s.2.2
  let y ← act C nm Mac F expandA (third i c) ch s.2.1 s.2.2
  pure (x.1, y.1, fun j => if j = c then x.2 else if j = i then o.getD fun _ => none else y.2)
/-- The ten rounds. The attack reads the draws of `c` and of the other honest party, and none of party `i`. -/
def attack (c i : Party) (roles : Roles) (fc fh : Str32) (cc ch : Party → κ.Coins) :
    Below G κ Yb (PState G κ × PState G κ × Travel G κ) :=
  (List.range 10).foldlM (fun s _ => attackRound C nm Mac F expandA c i cc ch s)
    (PState.init c roles fc, PState.init (third i c) roles fh, fun _ _ => none)
end Prog
variable {C : Code G L} {nm : Str64 → Bytes → Str64} {Mac : Str32 → Bytes → Tag} {w : Setup G κ (Yb × Link L)}
variable [Fintype Yb] [Nonempty Yb] {X α : Type} {RX : X → Type} {c : Party} {g : (x : Call G κ ⊕ X) → Two Call.Reply RX x}
theorem result_own' (hg : ∀ x, g (.inl x) = w.g x) (p : Party) (s : List (Run G κ (Yb × Link L))) (q : Prog (PCall G κ) PCall.Reply α) :
    result g ((q.via (own w.F (w.coins p))).serve (host C nm Mac w.F c w.expandA (fun _ => (.real : Mode G κ _ X RX))
      fun _ => .byRecord) s) = (result (w.ans p) q).map (·, s) := by
  rw [serve_via]
  refine result_serve g _ _ s (fun x => ?_) q
  cases x with
  | oracle x => exact congrArg (fun y => some (y, s)) (hg x)
  | _ => rfl
theorem result_ownLink' (hg : ∀ x, g (.inl x) = w.g x) (p : Party) (s : List (Run G κ (Yb × Link L))) (st : PState G κ) (ρ : ℕ) (j v : Party)
    (q : LProg G L α) : result g ((q.via (ownLink Mac w.F p (w.coins p) st ρ j v)).serve (host C nm Mac w.F c w.expandA
      (fun _ => (.real : Mode G κ _ X RX)) fun _ => .byRecord) s) = (result (ends Mac w p st ρ j v) q).map (·, s) := by
  rw [serve_via]
  refine result_serve g _ _ s (fun x => ?_) q
  rcases x with y | y | b
  exacts [rfl, rfl, (result_own' hg p s _).trans (by rw [(Calm.headsFrom ..).result]; rfl)]
theorem result_act (hg : ∀ x, g (.inl x) = w.g x) (p : Party) {n : ℕ} {s s' : Stand G κ} {z : Travel G κ} (f : Fine w n s)
    (hself : ∀ i, s.2 i i = none) (rd : Ready w n s) (e : Steps w s s')
    (wire : ∀ i j, j ≠ i → z j i = wired C nm Mac w j (s.1 j) (n - 1) i (s.2 j i)) (l : List (Run G κ (Yb × Link L))) :
    result g ((act C nm Mac w.F w.expandA p (w.coins p) (s.1 p) z).serve (host C nm Mac w.F c w.expandA
      (fun _ => (.real : Mode G κ _ X RX)) fun _ => .byRecord) l) =
      some ((s'.1 p, pairUp (p + 1) p (wired C nm Mac w p (s'.1 p) n (p + 1) (s'.2 p (p + 1)))
        (wired C nm Mac w p (s'.1 p) n (p + 2) (s'.2 p (p + 2)))), l) := by
  obtain ⟨h1, h2, h21, t1, t2, all⟩ := Control.parties p
  have take {j : Party} (hj : j ≠ p) (l : List (Run G κ (Yb × Link L))) : result g ((if n ≤ 2 then
      pure (some ((z j p).bind Sum.getLeft?)) else (arrive C nm (s.1 p).roles (s.1 p).sid (n - 1) j p
        ((z j p).bind Sum.getRight?)).via (ownLink Mac w.F p (w.coins p) (s.1 p) (n - 1) j j) : Below G κ Yb _).serve
      (host C nm Mac w.F c w.expandA (fun _ => (.real : Mode G κ _ X RX)) fun _ => .byRecord) l) = some (some (s.2 j p), l) := by
    rw [wire p j hj]
    split
    · rename_i a; rw [wired_left (rd.1 a j p)]; rfl
    · rw [result_ownLink' hg, result_arrive (rd.2 (by omega)) hj]; rfl
  have t3 : third p (p + 1) = p + 2 := (by decide : ∀ c : Party, third c (c + 1) = c + 2) p
  have ib : pairUp (p + 1) p (s.2 (p + 1) p) (s.2 (p + 2) p) = fun j => s.2 j p := funext fun j => by
    rcases all j with rfl | rfl | rfl <;> simp [pairUp, t3, *, h1.symm, h2.symm]
  simp only [act, serve_seq, result_seq, Option.bind_some, (f p).1, take h1, take h2,
      Option.map_some, ib, Option.elim_some, result_own' hg, Control.result_of_ev (e p), result_ownLink' hg, result_travel,
      serve_pure]
  rfl
theorem result_receive' (hg : ∀ x, g (.inl x) = w.g x) {n : ℕ} {s : Stand G κ} {r : Run G κ (Yb × Link L)} {i : Party}
    (hi : i ≠ c) (hc : r.coins i = w.coins i) (rd : Ready w n s) (hself : s.2 i i = none) (hp : r.party i = s.1 i)
    (hst : (s.1 i).stage = n)
    (hsent : n ≤ 2 → (if 1 ≤ n then r.sent (n - 1) (third i c) i else none) = s.2 (third i c) i) {z : Travel G κ}
    (hz : ∀ j, j ≠ i → z j i = wired C nm Mac w j (s.1 j) (n - 1) i (s.2 j i)) :
    result g (receive C nm Mac w.F c (.real : Mode G κ _ X RX) .byRecord r i ((z c i).bind Sum.getLeft?) true
      fun j => (z j i).bind Sum.getRight?) = some (some fun j => s.2 j i, r) := by
  obtain ⟨n₁, n₂, -⟩ := third_facts i c hi
  unfold receive
  dsimp only
  rw [hp, hst]
  split
  · rename_i l
    rw [hz c hi.symm, wired_left (rd.1 l c i), inbox_eq hi hself (by rw [hp, hst]) (fun _ => by omega) (hsent l)]; rfl
  rename_i l
  simp only [result_seq, result_link hg hc, hp, hz c hi.symm, hz _ n₂, result_arrive (rd.2 (by omega)) hi.symm,
    result_arrive (rd.2 (by omega)) n₂, Option.map_some, Option.bind_some]
  refine congrArg (fun o => some (some o, r)) (funext fun j => ?_)
  unfold pairUp
  split_ifs with a b
  exacts [a ▸ rfl, b ▸ rfl, by rw [by_contra fun x => b (peer_of i j c hi a x), hself]]
theorem early {n : ℕ} {s : Stand G κ} (k : Whole.Witness.Keyed w n s) (hn : n ≤ 2) :
    s.2 = if n = 0 then fun _ _ => none else if n = 1 then w.first else w.second := by
  choose st₀ e₀ me₀ roles₀ stage₀ heard₀ using w.round₀
  choose st₁ e₁ me₁ roles₁ stage₁ heard₁ heard₁' using fun i => w.round₁ (me₀ i) (roles₀ i) (heard₀ i)
  rcases k with ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, s₁, h, h'⟩ | ⟨h3, -⟩
  · rfl
  · obtain rfl := Whole.Witness.steps_eq (show Steps w (start w) (st₀, w.first) from e₀) h
    rfl
  · obtain rfl := Whole.Witness.steps_eq (show Steps w (start w) (st₀, w.first) from e₀) h
    obtain rfl := Whole.Witness.steps_eq (show Steps w (st₀, w.first) (st₁, w.second) from fun i => by rw [PState.step, stage₀]; exact e₁ i) h'
    rfl
  · omega
variable (C nm Mac w c) in
/-- After `n` rounds the run and the attack hold the states and the messages of the honest run `w`. -/
structure At' (i : Party) (n : ℕ) (s : Stand G κ) (r : Run G κ (Yb × Link L)) (cs : PState G κ × PState G κ × Travel G κ) : Prop where
  coins : r.coins i = w.coins i
  party : r.party i = s.1 i
  sent₀ : r.sent 0 (third i c) = w.first (third i c)
  sent₁ : r.sent 1 (third i c) = w.second (third i c)
  own : cs.1 = s.1 c
  other : cs.2.1 = s.1 (third i c)
  wire : ∀ i j, j ≠ i → cs.2.2 j i = wired C nm Mac w j (s.1 j) (n - 1) i (s.2 j i)
theorem round' (hg : ∀ x, g (.inl x) = w.g x) {i : Party} (hi : i ≠ c) {n : ℕ} (hn : n < 10) {s s' : Stand G κ} {r : Run G κ (Yb × Link L)}
    {cs} (h : At' C nm Mac w c i n s r cs) (f : Fine w n s) (hself : ∀ i, s.2 i i = none)
    (rd : Ready w n s) (e : Steps w s s') (k : Whole.Witness.Keyed w n s) :
    ∃ r' cs', result g ((attackRound C nm Mac w.F w.expandA c i (w.coins c) (w.coins (third i c)) cs).serve (host C nm Mac w.F c w.expandA
      (fun _ => (.real : Mode G κ _ X RX)) fun _ => .byRecord) [r]) = some (cs', [r']) ∧ At' C nm Mac w c i (n + 1) s' r' cs' := by
  obtain ⟨n₁, n₂, -⟩ := third_facts i c hi
  obtain ⟨st, sh, z⟩ := cs
  obtain ⟨coins, party, sent₀, sent₁, own, other, wire⟩ := h
  dsimp only at own other wire
  subst own other
  have nd : ¬ (s.1 i).done := by
    rw [PState.done, (f i).1, (f i).2.1]; simp; omega
  have d1 := result_deliver hg hi coins (by rw [party]; exact nd)
    (result_receive' hg hi coins rd (hself _) party (f _).1 (fun l => by
      rw [early k l]
      interval_cases n
      · rfl
      · exact congrFun sent₀ i
      · exact congrFun sent₁ i) (wire _))
    (by rw [party]; exact e i)
  rw [party, (f _).1] at d1
  have keep (m : ℕ) : (r.after i n (some (s'.2 i, s'.1 i))).sent m (third i c) = r.sent m (third i c) := by
    simp only [Run.after]
    by_cases hm : m = n
    · subst hm; rw [update_self, update_of_ne n₂]
    · rw [update_of_ne hm]
  let W (a b : Party) := wired C nm Mac w a (s'.1 a) n b (s'.2 a b)
  refine ⟨r.after i n (some (s'.2 i, s'.1 i)), (s'.1 c, s'.1 (third i c), fun j =>
    if j = c then pairUp (c + 1) c (W c (c + 1)) (W c (c + 2)) else
    if j = i then (some (pairUp c i (W i c) (W i (third i c)))).getD (fun _ => none) else
      pairUp (third i c + 1) (third i c) (W (third i c) (third i c + 1)) (W (third i c) (third i c + 2))), ?_, coins, update_self .., (keep 0).trans sent₀,
    (keep 1).trans sent₁, rfl, rfl, fun a b ne => ?_⟩
  · simp only [attackRound, serve_seq, serve_call, result_seq, d1, Option.bind_some, result_act hg _ f hself rd e wire, serve_pure]
    rfl
  · show _ = W b a
    dsimp only
    generalize W = W
    have key : ∀ c i a b : Party, i ≠ c → b ≠ a → (if b = c then pairUp (c + 1) c (W c (c + 1)) (W c (c + 2)) else
      if b = i then (some (pairUp c i (W i c) (W i (third i c)))).getD (fun _ => none) else
      pairUp (third i c + 1) (third i c) (W (third i c) (third i c + 1)) (W (third i c) (third i c + 2))) a = W b a := by
      intro c i a b hi ne
      fin_cases c <;> fin_cases i <;> fin_cases a <;> fin_cases b <;> first | exact absurd rfl hi | exact absurd rfl ne | rfl
    exact key c i a b hi ne
theorem rounds' (hw : w.Good) (hg : ∀ x, g (.inl x) = w.g x) {i : Party} (hi : i ≠ c) (l : List ℕ) {n : ℕ} (hn : n + l.length = 10) {s : Stand G κ}
    {r : Run G κ (Yb × Link L)} {cs} (h : At' C nm Mac w c i n s r cs) (f : Fine w n s)
    (e : Leads w l.length n s) (k : Whole.Witness.Keyed w n s) :
    ∃ r' cs' s', result g ((l.foldlM (fun s _ => attackRound C nm Mac w.F w.expandA c i (w.coins c) (w.coins (third i c)) s) cs).serve
      (host C nm Mac w.F c w.expandA (fun _ => (.real : Mode G κ _ X RX)) fun _ => .byRecord) [r]) = some (cs', [r']) ∧
      At' C nm Mac w c i 10 s' r' cs' ∧ Agree w.expandA s'.1 := by
  induction l generalizing n s r cs with
  | nil => exact ⟨r, cs, s, rfl, by simpa [show n = 10 from hn] using h, e⟩
  | cons a l ih =>
    obtain ⟨hself, rd, s', e₁, f', e₂⟩ := e
    rw [List.length_cons] at hn
    obtain ⟨r', cs', d, h'⟩ := round' hg hi (by omega) h f hself rd e₁ k
    rw [List.foldlM_cons, serve_seq, result_seq, d, Option.bind_some]
    exact ih (by omega) h' f' e₂ (k.step hw f e₁)
/-- If party `i` of a new run is given, in rounds 0 and 1, broadcasts that the other honest party made on draws known to the
forger, then `i` keeps a share, and the forger's two states hold all three pieces of its key. -/
theorem replay_breaks (hw : w.Good) (hg : ∀ x, g (.inl x) = w.g x) {i : Party} (hi : i ≠ c) (r : Run G κ (Yb × Link L))
    (h₁ : r.coins i = w.coins i) (h₂ : r.party i = .init i w.roles (w.fresh i))
    (h₃ : r.sent 0 (third i c) = w.first (third i c)) (h₄ : r.sent 1 (third i c) = w.second (third i c)) :
    ∃ cs r', result g ((attack C nm Mac w.F w.expandA c i w.roles (w.fresh c) (w.fresh (third i c)) (w.coins c) (w.coins (third i c))).serve
      (host C nm Mac w.F c w.expandA (fun _ => (.real : Mode G κ _ X RX)) fun _ => .byRecord) [r]) = some (cs, [r']) ∧
      AgreeShares w.expandA fun j => if j = c then cs.1.kept else if j = i then (r'.party i).kept else cs.2.1.kept := by
  obtain ⟨r', cs, s, e, h', ha⟩ := rounds' (C := C) (nm := nm) (Mac := Mac) hw hg hi (List.range 10) rfl (r := r)
    (cs := (PState.init c w.roles (w.fresh c), PState.init (third i c) w.roles (w.fresh (third i c)), fun _ _ => none))
    ⟨h₁, h₂, h₃, h₄, rfl, rfl, fun _ _ _ => rfl⟩ fine_start (leads hw) (.inl ⟨rfl, rfl⟩)
  refine ⟨cs, r', e, (congrArg (AgreeShares w.expandA) (funext fun j => ?_)).mpr ha⟩
  split_ifs with a b
  · rw [h'.own, a]
  · rw [h'.party, b]
  · rw [h'.other, peer_of i j c hi a b]
/-- The broadcasts of the lower honest party do not depend on the draws of the higher one, so those of an earlier run fit. -/
theorem replay_fits {w w₀ : Setup G κ (Yb × Link L)} {i h : Party} (lt : h < i) (e₁ : ∀ j ≠ i, w₀.coins j = w.coins j)
    (e₂ : w₀.fresh h = w.fresh h) : w₀.first h = w.first h ∧ w₀.second h = w.second h := by
  have a : w₀.hello h = w.hello h := by
    unfold Setup.hello Setup.ek; rw [e₂, e₁ h lt.ne]
  have b : w₀.cts h = w.cts h := by
    unfold Setup.cts
    refine List.map_congr_left fun j hj => ?_
    have : j < h := by simpa using hj
    unfold Setup.enc Setup.ek; rw [e₁ h lt.ne, e₁ j (this.trans lt).ne]
  exact ⟨by unfold Setup.first; rw [a], by unfold Setup.second; rw [b]⟩
/-- **A replay breaks the key.** Let `i` be the higher honest party, and let `w₀` be an earlier run. A new run `r` has fresh draws for
`i`, and holds the lower honest party's broadcasts of `w₀`. The attack reads the earlier coins of `c` and the earlier draws of the
lower party, and none of `i`. Party `i` keeps a share, and the attack's two states hold shares that agree with it. -/
theorem replayed {w₀ : Setup G κ (Yb × Link L)} (hw : w.Good) (hg : ∀ x, g (.inl x) = w.g x) {i : Party} (hi : i ≠ c)
    (lt : third i c < i) (e₁ : ∀ j ≠ i, w₀.coins j = w.coins j) (e₂ : w₀.fresh (third i c) = w.fresh (third i c))
    (r : Run G κ (Yb × Link L)) (h₁ : r.coins i = w.coins i) (h₂ : r.party i = .init i w.roles (w.fresh i))
    (h₃ : r.sent 0 (third i c) = w₀.first (third i c)) (h₄ : r.sent 1 (third i c) = w₀.second (third i c)) :
    ∃ cs r', result g ((attack C nm Mac w.F w.expandA c i w.roles (w.fresh c) (w₀.fresh (third i c)) (w₀.coins c)
      (w₀.coins (third i c))).serve
      (host C nm Mac w.F c w.expandA (fun _ => (.real : Mode G κ _ X RX)) fun _ => .byRecord) [r]) = some (cs, [r']) ∧
      AgreeShares w.expandA fun j => if j = c then cs.1.kept else if j = i then (r'.party i).kept else cs.2.1.kept := by
  obtain ⟨a, b⟩ := replay_fits lt e₁ e₂
  rw [e₁ c hi.symm, e₁ _ lt.ne, e₂]
  exact replay_breaks hw hg hi r h₁ h₂ (h₃.trans a) (h₄.trans b)
end Nunatak.Engine.Keygen.Wire.Witness.Replay
