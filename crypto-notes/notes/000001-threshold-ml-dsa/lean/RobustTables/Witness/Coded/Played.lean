import RobustTables.Witness.Coded.Wins
import RobustTables.Witness.Coded.Met
import RobustTables.Witness.SwornRunFirst

/-! # An honest account is given and answered in the game on finite data

The adversary writes all its calls as data. It reads the message of the prover as lists, and forms the summary from these lists and from the tidy rows for single keys. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTools (Checks Accounting)
open RobustTables.Sworn (Fns Keys low more keysIn Told statementOf)
open RobustTables.Sworn.Blinding (routes)
open RobustTables.Witness.Controls (key_ends)
open MoulinCores.Witness (fixed_of_lazy)
open Adaptive.Records (Scheme)
open Coded Coded.Sworn Giving
set_option linter.unusedSectionVars false
namespace Coding
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C C' : Finset p.Party} {α β : Type}

/-! ## The adversary -/
def moved (x : X.Move) (h : Bare x) : Player Y C (Option x.Reply) := deed' (.move x h)
theorem bare {x : X.Move} (h : Bare x) : Bare x := h
theorem bare_making (y : Item) : Bare (X := X) (.late (.call (making y) fun _ => {})) := ⟨rfl, by cases y <;> exact nofun⟩
/-- Makes the items, and names zero points. -/
def stocked : List Item → Player Y C Unit
  | [] => pure ()
  | y :: L => do let _ ← moved (.late (.call (making y) fun _ => {})) (bare_making y); let _ ← moved (.name (some y) {} 0) (bare ⟨rfl, rfl⟩); stocked L
/-- The key, the batch of the attempt `a`, the lock, ready and pass of `j` with `K = {a}`, zero points with no listed stream, and single keys. -/
def opened (j : p.Party) (a : Name) : Player Y C (Option (Option X.Keys)) := do
  let b := X.batch (.attempt a)
  let _ ← moved (.late (.call .key fun _ => {})) (bare ⟨rfl, nofun⟩); let _ ← moved (.name none {} 0) (bare ⟨rfl, rfl⟩); stocked (X.items b)
  let _ ← moved (.lock j b) (bare trivial); let _ ← moved (.ready j b) (bare trivial); let _ ← moved (.pass j b {a}) (bare trivial)
  deed' (.fix ⟨0, 0, [], [], []⟩)
  moved (.single j a) (bare trivial)
/-- The summary that the coordinator forms from lists. -/
def brief (S : Statement Y) (j : p.Party) (c : X.Fore ⊕ X.Aft) (st : Y.Dg) (m : Said Y C) : Brief Y C := ⟨j, Ledger.sourcesOf c, st, S, m, fun _ => [], fun _ => ([], 0)⟩
/-- The account of `j` on the claim `c` with the rows `S`, and the answer of holder `l` on its summary. -/
def asked' (S : Statement Y) (j l : p.Party) (c : X.Fore ⊕ X.Aft) : Player Y C (Option (Said Y C × Option Y.Γ.Sig) × Option ((c : Ring) → Y.carrier c)) := do
  let r ← deed' (.prove j c)
  let st : Y.Dg ← deed' (.ask (.name j c))
  match r with
  | some (m, some σ) => (r, ·) <$> deed' (.answer l (brief S j c st m) σ)
  | _ => pure (r, none)
/-- The whole adversary. -/
def scripted (j l : p.Party) (a : Name) : Player Y C (Option (Said Y C × Option Y.Γ.Sig) × Option ((c : Ring) → Y.carrier c)) := do
  let y := ((← opened j a).bind id).getD 0
  asked' (onKeys a y).tidy j l (.inl (.keys a y))
/-- The prover has sent two parts with a signature, and the holder has sent values. -/
def Given (r : Option (Said Y C × Option Y.Γ.Sig) × Option ((c : Ring) → Y.carrier c)) : Prop := (∃ m σ, r.1 = some (m, some σ) ∧ m.length = 2) ∧ r.2 ≠ none

/-! ## Its decoding -/
variable (T : Y.Streams C)
theorem stocked_via (L : List Item) : (stocked L).via (decoding T) = Giving.stock (Y := Y) (C := C) L := by
  induction L with
  | nil => rfl
  | cons y L ih => simp only [stocked, Giving.stock, via_bind, ih]; rfl
theorem answer_via (l : p.Party) (s : Brief Y C) (σ) : (deed' (.answer l s σ)).via (decoding T) = call' (.answer l s.read σ) := via_call ..
variable {T} {Q : ℕ} {key : Key} {g : Fns Y C} {t : Y.Streams C} {ε : ℝ} {b : Keys Y}
theorem opened_ends (ok : X.Ok ε) (hk : KeyTest key.2) {j a} (hj : j ∈ X.makers (.attempt a) \ C) :
    Ends C' Q key g t (fun r u b' => b' = b ∧ u.2.fixed ≠ none ∧ u.2.proved = (fun _ _ => none) ∧ ∃ y, r = some (some y) ∧ Told u.1 j (.inl (.keys a y)))
      ((opened j a).via (decoding T)) (({}, {}, {}), {}) b := by
  simp only [opened, via_bind, stocked_via]
  have mem : Item.attempt a ∈ X.items (X.batch (.attempt a)) := ((ok.items _).2 _).2 rfl
  refine on_move id fun r hr _ _ => ?_
  rw [(key_ends hk).1 (mem_call hr)]
  refine on_pure id rfl fun _ => ends_then (stock_ends (D := ∅) _ ⟨rfl, by simp [Front.note], nofun, by simp [Front.note]⟩) ?_
  rintro _ ⟨⟨F, W, V⟩, _⟩ b ⟨h, rfl, rfl⟩
  obtain ⟨stage, spoiled, chosen⟩ := h.still
  dsimp only at h stage spoiled chosen
  have lock : F.MayLock C j (X.batch (.attempt a)) := ⟨hj, by rw [stage], h.first, fun y hy => h.named y (.inr hy)⟩
  refine on_move id fun r hr _ _ => ?_
  change r ∈ (fixed _ (Firm.move C C' Q key (.lock j _) _)).support at hr
  rw [Firm.move, if_pos lock] at hr
  obtain ⟨rows, -, hr⟩ := Pairs.mem_seq.1 hr
  obtain ⟨_, -, hr⟩ := Pairs.mem_seq.1 hr
  rw [Pairs.mem_pure.1 hr]
  refine on_pure id rfl fun _ => on_pure id rfl fun _ => ?_
  refine ends_then (T := fun _ u b' => u = (_, { fixed := some ({}, T) }) ∧ b' = b) (ends_call (.fix {} T) fun y hy => by
    rw [mem_lawWith_pure.1 hy]; exact ⟨rfl, rfl⟩) ?_
  rintro _ _ _ ⟨rfl, rfl⟩
  refine (on_move id fun r hr v e => ?_ : Ends _ _ _ _ _ _ (play' (.single j a) >>= pure) _ _)
  have att : a ∈ X.attempts (X.batch (.attempt a)) := List.mem_filterMap.2 ⟨_, mem, rfl⟩
  change r ∈ (fixed _ (Firm.move C C' Q key (.single j a) _)).support at hr
  rw [Firm.move, if_pos (by simp [Front.Audits, Front.note, Front.move, spoiled, chosen, att])] at hr
  obtain ⟨k, -, rfl⟩ := Pairs.mem_map.1 hr
  exact ends_pure ⟨rfl, nofun, rfl, _, eq_of_heq e, by simp [Told, Front.tell]⟩

/-! ## A statement with no input and no product has empty parts -/
/-- The statement has no input, no product and no level. -/
def Flat (S : Y.Statement) : Prop := ∀ c, (S c).inner = [] ∧ (S c).blocks = [] ∧ (S c).Plain
theorem Flat.depth {S : Y.Statement} (h : Flat S) : Checks.depth (G := (Y.accounting C).toChecks) S = 0 :=
  (Finset.sup_eq_bot_iff ..).2 fun c _ => by rw [(h c).2.1]; rfl
theorem Flat.part {S : Y.Statement} (h : Flat S) (u hand) : Checks.part (G := (Y.accounting C).toChecks) S u hand = 0 := by
  funext c m
  refine if_neg ?_
  simp only [Checks.Used, (h c).1, (h c).2.1, (h c).2.2]
  split_ifs <;> simp
theorem flat_keys (a : Name) (y : X.Keys) : Flat (Ledger.onKeys (Y := Y) a y) := fun c => by
  cases c <;> simp [Ledger.onKeys, Ledger.plain, Ledger.rows, RobustTools.Claim.Plain, RobustTools.Claim.products, RobustTools.Claim.all, List.flatMap_eq_nil_iff]
  intro q i hq
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hq)
  rfl
theorem flat_prove {S : Y.Statement} (flat : Flat S) {j st h} (sound : ∀ w e, Checks.Sound (G := (Y.accounting C).toChecks) S (Accounting.masked w j st S j (h j)) e)
    (b : Keys Y) : ∃ x y, lawWith (bench g t) (Ledger.act (.prove j st S h)) (b, ()) = .pure (some [(0, x), (0, y)], b, ()) := by
  have go (u : (Y.accounting C).Talk) : ¬ Checks.Stops (G := (Y.accounting C).toChecks) S u := fun ⟨c, i, lt, _⟩ => by
    rw [(flat c).2.1] at lt; exact Nat.not_lt_zero _ lt
  have ask (r d) : lawWith (desk g) (lift (Ledger.extra (.inl (.step r d 0)))) (b, ()) = .pure (more g (.step r d 0), b, ()) := by
    rw [desk_lift]; exact PMF.pure_map _ _
  refine ⟨(more g (.step 1 st 0)).2, (more g (.step 2 (more g (.step 1 st 0)).1 0)).2, ?_⟩
  rw [Ledger.act, own, lawWith_call, bench, Giving.steps, Accounting.real, Checks.prove, if_pos (sound _ _), flat.depth]
  simp only [flat.part, Checks.talk, pure_bind, lawWith_seq, ask, PMF.pure_bind, if_neg (go _)]
  rfl
theorem write_zero (x y : (Y.accounting C).Coins) : Talk.write (G := (Y.accounting C).toChecks) 16 [(0, x), (0, y)] = [(fun _ => [], x), (fun _ => [], y)] := by
  have e (c : Ring) : trim ((List.range 16).map (0 : ℕ → Y.carrier c)) = [] := List.rdropWhile_eq_nil_iff.2 fun z hz => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz; simp
  simp only [Talk.write, List.map_cons, List.map_nil]
  congr 2 <;> [skip; congr 1] <;> exact funext e
theorem brief_read {S : Statement Y} (tidy : S.tidy = S) (j c st) (x y : (Y.accounting C).Coins) : (brief S j c st [(fun _ => [], x), (fun _ => [], y)]).read =
    (⟨j, Ledger.sourcesOf c, st, S.read, [(0, x), (0, y)], fun _ => [], fun _ => (0, 0)⟩ : Y.Summary C) := by
  have plain : (brief S j c st [(fun _ => [], x), (fun _ => [], y)]).Plain := ⟨tidy, by simp [brief, trim], fun _ => ⟨rfl, rfl⟩⟩
  rw [Brief.read]
  simp only [if_pos plain]
  rfl

/-- From a state in which a statement of this kind was told. -/
theorem asked_ends {s : X.State} {O : Y.Oath C} {j l c k W} {S : Statement Y} (hj : j ∉ C) (hl : l ∉ C) (fix : O.fixed = some k) (new : O.proved j c = none)
    (told : Told s j c) (named : Y.Stands s.1 (Ledger.sourcesOf c)) (world : fixed g ((Ledger.truePorts key s).world (Ledger.sourcesOf c) k.1) = .pure W)
    (claim : fixed g (Ledger.statement (Ledger.truePorts key s).early (Ledger.truePorts key s).late s.1 j c) = .pure S.read)
    (valid : Checks.Valid (G := (Y.accounting C).toChecks) S.read) (straight : Checks.Straight (G := (Y.accounting C).toChecks) S.read)
    (sound : ∀ (h : (Y.accounting C).Hand) e, (∀ r, (h r).1 = W.hand C' Y.away Y.toWords j r) → Checks.Sound (G := (Y.accounting C).toChecks) S.read h e)
    (flat : Flat S.read) (tidy : S.tidy = S) (signs : Signs b j) :
    Ends C' Q key g t (fun r _ _ => Given r) ((asked' S j l c).via (decoding T)) (s, O) b := by
  let z (m : (Y.accounting C).Talk) : Y.Summary C := ⟨j, Ledger.sourcesOf c, more g (.name j c), S.read, m, fun _ => [], fun _ => (0, 0)⟩
  have first : (deed' (.prove j c)).via (decoding T) = Option.map (Prod.map (Talk.write 16) id) <$> call' (.prove j c) := via_call ..
  have second : (deed' (.ask (.name j c))).via (decoding T) = call' (.ask (.name j c)) := via_call ..
  rw [asked', via_bind, first, bind_map_left]
  refine ends_then (T := fun r u b' => u.1 = s ∧ u.2.fixed = some k ∧ b'.key = b.key ∧ ∃ x y σ, r = some ([(0, x), (0, y)], some σ) ∧
    Y.Γ.checks (b.key j).1 (Y.code (.summary j (more g (.summary (z [(0, x), (0, y)]))))) σ) (ends_call (.prove j c) fun y hy => ?_) ?_
  · obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
    simp only [Ledger.deed, Ledger.proving, fix, new, Option.elim_some, Option.elim_none, if_neg hj] at hu
    rw [port_seq g t (v := Told s j c) rfl, if_pos told, port_seq g t world, port_seq g t claim, port_seq g t (v := more g (.name j c)) rfl] at hu
    obtain ⟨x, y, e⟩ := flat_prove (g := g) (t := t) flat (j := j) (st := more g (.name j c))
      (h := fun l => Ledger.withKnown k.2 j (more g (.name j c)) S.read l (W.hand C' Y.away Y.toWords l)) (fun w e => sound _ e fun _ => rfl) b
    rw [lawWith_seq, e, PMF.pure_bind] at hu
    obtain ⟨v, hv, hu⟩ := mem_lawWith_seq.1 hu
    rw [mem_lawWith_pure.1 hu]
    rw [Option.elim_some, port_seq g t (v := more g (.summary (z _))) rfl, lawWith_map, bench_sign, PMF.map_comp, PMF.mem_support_map_iff] at hv
    obtain ⟨σ, hσ, rfl⟩ := hv
    obtain ⟨σ, rfl, ok⟩ := signs _ σ hσ
    exact ⟨rfl, rfl, rfl, x, y, σ, rfl, ok⟩
  rintro _ ⟨s', O'⟩ b' ⟨e, fix', keys, x, y, σ, rfl, ok⟩
  obtain rfl : s = s' := e.symm
  dsimp only at fix'
  rw [via_bind, second]
  refine ends_then (T := fun r u b'' => r = more g (.name j c) ∧ u = (s, O') ∧ b'' = b') (ends_call (.ask (.name j c)) fun y hy => ?_) ?_
  · obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hu
    rw [bench_port, show fixed g ((Ledger.truePorts key s).extra (.inl (.name j c))) = .pure (more g (.name j c)) from rfl, PMF.pure_map,
      PMF.mem_support_pure_iff] at hv
    rw [hv]; exact ⟨rfl, rfl, rfl⟩
  rintro _ _ _ ⟨rfl, rfl, rfl⟩
  have third : (deed' (.answer l (brief S j c (more g (.name j c)) [(fun _ => [], x), (fun _ => [], y)]) σ)).via (decoding T) =
      call' (.answer l (z [(0, x), (0, y)]) σ) := by rw [answer_via, brief_read tidy]
  rw [Option.map_some, Prod.map_apply, write_zero]
  refine (congrArg (Ends C' Q key g t _ · _ _) ((via_map ..).trans (congrArg (_ <$> ·) third))).mpr ?_
  refine ends_then (T := fun r _ _ => r ≠ none) (ends_call (.answer l (z _) σ) fun y hy => ?_) fun r _ _ h => ends_pure ⟨⟨_, σ, rfl, rfl⟩, h⟩
  obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hu
  simp only [Ledger.answering, fix', Option.elim_some] at hv
  rw [if_pos ⟨hl, named, valid, straight, congrArg (· + 2) (flat.depth (C := C)).symm⟩, port_seq g t (v := more g (.summary (z _))) rfl, lawWith_seq, bench_check, PMF.pure_bind] at hv
  dsimp only at hv
  rw [if_pos ⟨keys ▸ ok, fun e => e.1⟩] at hv
  obtain ⟨_, -, hv⟩ := mem_lawWith_seq.1 hv
  obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hv
  exact nofun
theorem scripted_ends (honest : CodedHonest) (forms : CodedForms) (fine : X.Fine C C' ε) (ok : Y.Ok C) (hk : KeyTest key.2) {j l : p.Party} {a : Name}
    (hj : j ∈ X.makers (.attempt a) \ C) (hl : l ∉ C) (signs : Signs b j) :
    Ends C' Q key g t (fun r _ _ => Given r) ((scripted j l a).via (decoding T)) (({}, {}, {}), {}) b := by
  rw [scripted, via_bind]
  refine ends_then (T := fun r u b' => (b' = b ∧ u.2.fixed ≠ none ∧ u.2.proved = (fun _ _ => none) ∧ ∃ y, r = some (some y) ∧ Told u.1 j (.inl (.keys a y))) ∧
    RobustTables.Sworn.Kept C C' key (routes g) u.1) (fun y hy => ⟨opened_ends fine.ok hk hj y hy,
    ends_kept fine _ (Sworn.keeps p X C C' Q ε key _ fine).1 y hy⟩) ?_
  rintro _ ⟨s, O⟩ _ ⟨⟨rfl, fix, new, y, rfl, told⟩, kept⟩
  obtain ⟨k, fix⟩ := Option.ne_none_iff_exists'.1 fix
  have read : (onKeys (Y := Y) a y).tidy.read = Ledger.onKeys a y :=
    (funext fun c => (forms.1 _ _ rank (onKeys a y c) (onKeys a y c)).1).trans ((honest p X Y).2.1 a y)
  obtain ⟨named, sound⟩ := (Sworn.truth_of (Sworn.rowsExact_of Sworn.rowKey Sworn.rowWide) p X Y C C' ε key _ (keysIn g) _ j fine ok kept).1 _ told
  obtain ⟨valid, straight, -⟩ := Sworn.shapes p X Y C C' ε (routes g) s.1 j (.inl (.keys a y)) fine ok
  refine asked_ends (mem_sdiff.1 hj).2 hl fix (congrFun₂ new _ _) told ⟨named.1, named.2, Nat.zero_le _⟩ (fixed_world ..) (read ▸ rfl) (read ▸ valid)
    (read ▸ straight) (read ▸ sound k.1) (read ▸ flat_keys a y) (funext fun c => (forms.1 _ _ rank (onKeys a y c) (onKeys a y c)).2.1) signs

/-! ## From fixed functions to random oracles -/
theorem beside_law {G : Type} {R : G → Type} (Γ : Scheme) (n : ℕ) (E : Env G R) (c : Prog (G ⊕ Γ.Call n) (Two R (Scheme.Call.Reply Γ n)) α) :
    (Γ.beside n False E).law c = E.law (do
      let b ← sample (Γ.start n); Prod.fst <$> c.serve (fun | .inl z, b => (·, b) <$> call z | .inr x, b => Scheme.serve False x b) b) := by
  refine ext_mean fun φ => ?_
  have e : (Γ.beside n False E).answer = under E.answer (fun | .inl z, b => (·, b) <$> call z | .inr x, b => Scheme.serve False x b) := by
    funext x u
    rcases x with z | x
    · simp only [Common.under, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    · rfl
  rw [Env.law_sample_seq, mean_bind, Env.mean_law, e]
  refine (mean_bind _ _ _).trans (congrArg _ (funext fun b => ?_))
  refine (mean_map _ _ _).trans ?_
  rw [Env.mean_law]
  refine congrArg _ (funext fun s => ?_)
  rw [mean_lawWith_map, mean_lawWith_serve]
  rfl
theorem beside_fixed {G : Type} {R : G → Type} (Γ : Scheme) (n : ℕ) (ν : (z : G) → PMF (R z)) (c : Prog (G ⊕ Γ.Call n) (Two R (Scheme.Call.Reply Γ n)) α) {a : α}
    (h : a ∈ ((Γ.beside n False (Env.random ν)).law c).support) : ∃ g, a ∈ ((Γ.beside n False (Env.fixed g)).law c).support := by
  rw [beside_law, Env.law_random] at h
  obtain ⟨g, -, h⟩ := fixed_of_lazy _ h
  exact ⟨g, by rwa [beside_law, Env.law_fixed]⟩
end Coding
open Coding

/-- **An honest account is given and answered in the game on finite data, from the first state.** The adversary makes and names a batch, takes the honest preparer `j` through
lock, ready and pass, asks for single keys and for the account on them, forms the summary from lists and hands it to the honest holder `l`. Under random oracles, for a key
that passes its test and a scheme whose signatures always pass, `j` sends two parts with a signature and `l` sends values, with chance 1. -/
theorem coded_played {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters]
    {C C' : Finset p.Party} {ε : ℝ} (fine : X.Fine C C' ε) (ok : Y.Ok C) (Q : ℕ) {key : Key} (hk : KeyTest key.2) (η : Bytes → PMF Out) (ν : Shares → PMF Pair)
    (signs : ∀ k ∈ Y.Γ.keygen.support, ∀ m, ∀ s ∈ (Y.Γ.sign k.2 m).support, ∃ σ, s = some σ ∧ Y.Γ.checks k.1 m σ) {j l : p.Party} {a : Name}
    (hj : j ∈ X.makers (.attempt a) \ C) (hl : l ∉ C) :
    (Y.Γ.beside p.N False (oraclesBy Y C η ν)).Pr (tested C' Q key (scripted j l a) fun r _ _ _ => pure (Given r)) = 1 := by
  obtain ⟨same, names, -⟩ := codedGame p X Y C C' Q ε fine ok
  rw [names, Prog.Same.pr (same key _ _ _)]
  suffices h : ∀ r ∈ ((Y.Γ.beside p.N False (Y.oraclesBy C η ν)).law (Ledger.tested C' Q key (decoded (scripted j l a)) fun r _ _ _ => pure (Given r))).support, r by
    rw [Env.Pr, (PMF.apply_eq_one_iff _ _).2 (Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun r hr => eq_true (h r hr)⟩)]
    rfl
  intro r hr
  obtain ⟨g, hr⟩ := beside_fixed _ _ _ _ hr
  obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨b, hb, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  change y ∈ (lawWith (desk g) _ (b, ())).support at hy
  obtain ⟨⟨t, v⟩, ht, hy⟩ := mem_lawWith_seq.1 hy
  obtain rfl : v = (b, ()) := by
    rw [lawWith_sample, PMF.mem_support_map_iff] at ht
    obtain ⟨_, -, e⟩ := ht
    exact (congrArg Prod.snd e).symm
  obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
  have sign : Signs b j := by
    obtain ⟨k, hk, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
    refine signs _ ((PMF.mem_support_iff ..).2 fun e => (PMF.mem_support_iff ..).1 hk ?_)
    rw [each_apply]
    exact prod_eq_zero (mem_univ j) e
  have all : Ends C' Q key g t (fun r _ _ => Given r) (decoded (scripted j l a)) (({}, {}, {}), {}) b :=
    ends_then (T := fun _ u b' => u = (({}, {}, {}), {}) ∧ b' = b) (fun y hy => by
      rw [run_eq, serve_sample, lawWith_map, lawWith_sample, PMF.map_comp, PMF.mem_support_map_iff] at hy
      obtain ⟨_, -, rfl⟩ := hy
      exact ⟨rfl, rfl⟩) (by rintro T _ _ ⟨rfl, rfl⟩; exact scripted_ends codedHonest codedForms fine ok hk hj hl sign)
  rw [mem_lawWith_pure.1 hy]
  exact all z hz
/-- **These premises hold together** among 4 holders beside 1 and among 25 beside 8, for each set of at most `f` corrupt holders, with two different honest parties. The scheme in the
proof accepts all signatures and is not secure. -/
theorem coded_played_met : ∀ x ∈ [(4, 1), (25, 8)], ∃ (p : Profile) (X : Firm p), (p.N, p.f) = x ∧
    ∀ C : Finset p.Party, #C ≤ p.f → ∃ (_ : X.Letters) (Y : X.Ledger) (_ : Y.Letters) (C' : Finset p.Party) (key : Key) (j l : p.Party),
      X.Fine C C' (MoulinCores.bits 256) ∧ Y.Ok C ∧ j ∉ C ∧ l ∉ C ∧ l ≠ j ∧ ∀ Q η ν,
        (Y.Γ.beside p.N False (oraclesBy Y C η ν)).Pr (tested C' Q key (scripted j l 0) fun r _ _ _ => pure (Given r)) = 1 := by
  intro x hx
  obtain ⟨p, d, X, e, all⟩ := coded_met x hx
  refine ⟨p, X, e, fun C hC => ?_⟩
  obtain ⟨C', Y, fits⟩ := all ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure (some ()), fun _ _ _ => True⟩ 64 C ⟨0, fun _ _ _ => rfl⟩ hC
  obtain ⟨⟨i, -⟩, i', -⟩ := fits.letters
  obtain ⟨s, hs⟩ : ∃ s, KeyTest s := by
    by_contra! none
    have := MoulinTables.Witness.keysPass
    rw [show {s | KeyTest s} = ∅ from Set.eq_empty_of_forall_notMem none, MeasureTheory.measure_empty, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    norm_num at this
  obtain ⟨j, hj⟩ := (account_met (Y := Y) fits.fine 0).1
  obtain ⟨l, -, hl⟩ := exists_mem_notMem_of_card_lt_card (s := insert j C) (t := univ) (by
    have := card_insert_le j C
    have := fits.fine.ok.holders.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [card_univ, Fintype.card_fin]
    rcases hx with rfl | rfl <;> simp only [Prod.mk.injEq] at e <;> omega)
  rw [mem_insert, not_or] at hl
  have signs : ∀ k ∈ Y.Γ.keygen.support, ∀ m, ∀ s ∈ (Y.Γ.sign k.2 m).support, ∃ σ, s = some σ ∧ Y.Γ.checks k.1 m σ := by
    rw [fits.scheme]
    exact fun _ _ _ s h => ⟨(), (PMF.mem_support_pure_iff ..).1 h, trivial⟩
  obtain ⟨key, hk⟩ : ∃ key : Key, KeyTest key.2 := ⟨(0, s), hs⟩
  exact ⟨i, Y, i', C', key, j, l, fits.fine, fits.ok, (mem_sdiff.1 hj).2, hl.2, hl.1, fun Q η ν =>
    coded_played fits.fine fits.ok Q hk η ν signs hj hl.2⟩

end RobustTables.Witness
