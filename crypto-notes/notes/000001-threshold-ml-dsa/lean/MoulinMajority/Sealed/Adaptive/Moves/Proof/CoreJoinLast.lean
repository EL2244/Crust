import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreJoinStart
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreLens
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreKeyRun
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreTied
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreCaps
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Approvals (pubs)
open MoulinMajority.Threshold
open scoped ENNReal
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (Tally spentBy)
open Moulin.Proof.Box (Finds)
variable {w : Both W} {m : ℕ}

/-! ## The last step -/
theorem standing_member [Bad] (hG : G.Ok) {ρ i} (m : i ∈ G.members ρ) : ∃ k, k ∈ G.members ρ \ G.corrupt := by
  by_contra h
  have a := (hG.2 ρ).2.1
  have b := (hG.2 ρ).2.2.resolve_left (ne_empty_of_mem m)
  have c := card_le_card (show G.members ρ ⊆ G.members ρ ∩ G.corrupt from fun x v => mem_inter.2 ⟨v, by_contra fun n => h ⟨x, mem_sdiff.2 ⟨v, n⟩⟩⟩)
  unfold Setup.f at a; omega
/-- A share with the public part k stands at its place. -/
theorem at_place {d : Dict G} {z : GameState G} (t : d.stored = z.2.stored.map (·.2.1)) {F i k j} (m : (j, k) ∈ pubs z) (n : j ∉ F) (hj : ∀ j' ∈ i, j = j') :
    ∃ y ∈ z.2.stored[d.place true F (pubs z) i k]?, y.2.1 = k ∧ y.1 ∉ F ∧ ∀ j' ∈ i, y.1 = j' := by
  have st : k ∈ d.stored := by rw [t]; obtain ⟨y, my, e⟩ := List.mem_map.1 m; exact List.mem_map.2 ⟨y, my, congrArg Prod.snd e⟩
  have lt := List.findIdx_lt_length_of_exists (p := fun x => decide (x.2 = d.key true k ∧ x.1 ∉ F ∧ ∀ j ∈ i, x.1 = j)) ⟨_, m, decide_eq_true ⟨rfl, n, hj⟩⟩
  have ox := of_decide_eq_true (List.findIdx_getElem (w := lt))
  rw [Dict.place, if_pos st]
  generalize (pubs z).findIdx _ = no at lt ox ⊢
  have lt' : no < z.2.stored.length := lt.trans_eq (List.length_map _)
  rw [show (pubs z)[no] = (z.2.stored[no].1, z.2.stored[no].2.1) from List.getElem_map _] at ox
  exact ⟨_, List.getElem?_eq_getElem lt', ox⟩
/-- The places of shares, as the last step of the books reads them. -/
abbrev Both.place (w : Both W) := w.d.place true w.B.chest.vault.fallen (pubs w.z)
section
variable [Bad]
theorem record_low (h : w.Inv m) {i} (hi : i ∉ G.corrupt) {y} (my : y ∈ (w.S.desk i).records) : ∃ x, (i, y.1, x) ∈ w.z.2.stored := by
  obtain ⟨z, mz, rfl⟩ := List.mem_map.1 (id my)
  obtain ⟨-, o, v, H, a, -, wr, -⟩ := h.stores.made i hi z mz
  rw [Both.wrote, wrote] at wr
  split_ifs at wr with b
  have nb : ¬ isBatch o.t := fun c => b (by generalize o.t = t at c; cases t <;> first | rfl | cases c)
  obtain ⟨-, -, mem, -, -, -, com, -⟩ := key_wrote nb a.2.2.1 (a.1 ▸ a.2.2.2.1) wr
  exact (h.stores.game i hi _ my).1 i (mem_sdiff.2 ⟨by rw [com, ← a.1]; exact mem, hi⟩)
theorem fallen_books (h : w.Inv m) {i} : i ∈ w.B.chest.vault.fallen ↔ i ∈ G.corrupt := by rw [h.static.chest]; exact h.static.fallen i
theorem stored_at (hG : G.Ok) (h : w.Inv m) {key} (s : Stored w.S.log key) : ∃ y ∈ w.z.2.stored[w.place none key]?, y.2.1 = key ∧ y.1 ∉ G.corrupt := by
  obtain ⟨i, run, x, y, notes, e, st⟩ := s
  obtain ⟨mi, all⟩ := h.stores.logged i run x y notes key e st
  obtain ⟨k, mk⟩ := standing_member hG mi
  obtain ⟨v, mv⟩ := all k mk
  obtain ⟨z, e, e₁, e₂, -⟩ := at_place (i := none) h.static.tidy.stored (List.mem_map.2 ⟨_, mv, rfl⟩) (mt (fallen_books h).1 (mem_sdiff.1 mk).2) nofun
  exact ⟨z, e, e₁, mt (fallen_books h).2 e₂⟩
theorem kept_at (h : w.Inv m) {i k} {P : Vals → Prop} (c : ¬ w.S.log.Corrupt i ∧ ∃ y ∈ (w.S.desk i).records, y.1 = k ∧ P y.2.1) :
    ∃ y ∈ w.z.2.stored[w.place (some i) k]?, P y.2.2 ∧ y.1 ∉ G.corrupt := by
  obtain ⟨c, y, my, rfl, p⟩ := c
  have hi : i ∉ G.corrupt := fun u => c (h.static.log ▸ (h.static.bad i).2 u)
  obtain ⟨x, mx⟩ := record_low h hi my
  obtain ⟨z, e, e₁, -, e₂⟩ := at_place (i := some i) h.static.tidy.stored (List.mem_map.2 ⟨_, mx, rfl⟩) (mt (fallen_books h).1 hi) (fun _ u => Option.some.inj u)
  obtain ⟨j, k, v⟩ := z
  cases e₁; cases e₂ i rfl
  exact ⟨_, e, (h.stores.game _ hi y my).2 v (List.mem_of_getElem? e) ▸ p, hi⟩
theorem fresh_message (hG : G.Ok) (h : w.Inv m) {f : Claim} (new : ¬ Excused w.S.log f.1 f.2.1) :
    ∀ y ∈ w.z.2.sessions, y.1 = f.1.keyNo → w.z.2.Signed y.2.1 → y.2.2.1 ≠ f.2.1 := fun y my of sg e => new <| by
  obtain ⟨S, key', K, ts, past, ed, ne, of', ok⟩ := h.static.tidy.waves y my
  have asked (j) (m : j ∈ S \ G.corrupt) : Stored w.S.log key' ∧ w.Did j (Both.asks (W := W) key' S f.2.1 ts) := by
    obtain ⟨τ, mτ, e₁, e₂⟩ := sg j (by rw [ed]; exact m)
    exact e₁ ▸ e ▸ h.static.signed τ mτ S key' K ts _ past (e₂.trans ed) ne
  obtain ⟨j, mj, hj⟩ := Adaptive.Threshold.exists_honest hG ok
  exact ⟨key', S, ts, (asked j (mem_sdiff.2 ⟨mj, hj⟩)).1, of'.trans of, ok.1, ok.2.2.1,
    fun j m u => ⟨j, rfl, (asked j (mem_sdiff.2 ⟨m, fun v => u (h.static.log ▸ (h.static.bad j).2 v)⟩)).2⟩⟩
end
/-- The caps of the game follow from those of the log. -/
theorem capped_at {z : Stand G} (h : @Both.Inv (Bad.of z.fallen) G W w m) (ez : w.z = plainly z) (tl : Tally z) (c : Capped w.S.log) : z.Capped := by
  let _ := Bad.of z.fallen
  obtain ⟨-, r₁, r₂⟩ := h.static.room
  obtain ⟨c₀, c₂⟩ := h.static.caps
  have led (k) : ledAt z.fallen k z.w ≤ leaders w.z.1 k := by rw [ez]; exact Finset.le_sup (f := fun F => ledAt F k z.w) (mem_univ _)
  refine capped_of ((led 0).trans (c₀.trans (le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) c.1.1))) ((led 1).trans (le_trans (Nat.le_add_right ..) r₁))
    ((led 2).trans (c₂.trans (le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) c.1.2)))
    ((tl _).trans ((Finset.le_sup (f := fun F => spentBy F z.s) (mem_univ _)).trans (le_trans (Nat.le_add_right ..) (by rw [ez] at r₂; exact r₂))))
  · rintro rid ⟨ρ, root, e⟩; exact ⟨ρ, (h.runs.roots rid _ root e).2.2.1⟩
  · rintro rid ⟨S, key, ρ, root, e⟩; exact ⟨S, key, ρ, (h.runs.roots rid _ root e).2.2.1⟩
theorem judged_at (o : Oracles) (s : Seats W) (f : Claim) : ∃ v : Prop,
    fixed o (verify hash ⟨f.1.rho, o (.a f.1.rho), high f.1.t⟩ f.2.1 f.2.2) = .pure v ∧ fixed o (judged f s) =
      .pure (decide ((v ∧ KeyOnly.weight f.2.2.h ≤ 55) ∧ Stored s.log f.1 ∧ ¬ Excused s.log f.1 f.2.1 ∧ Budget s.log ∧ Capped s.log)) := by
  obtain ⟨v, hv⟩ : ∃ v, fixed o (verify hash ⟨f.1.rho, o (.a f.1.rho), high f.1.t⟩ f.2.1 f.2.2) = .pure v := ⟨_, rfl⟩
  refine ⟨v, hv, ?_⟩
  show fixed o (.ask (.a _) fun A => (verify hash ⟨_, A, _⟩ f.2.1 f.2.2 >>= _) >>= _) = _
  rw [fixed]
  simp only [fixed_bind, hv, PMF.pure_bind, fixed_pure]
  exact congrArg _ (decide_eq_decide.2 Iff.rfl)
theorem judged_lost (o : Oracles) (f : Claim) (s : Seats W) (b : ¬ (Budget s.log ∧ Capped s.log)) : fixed o (judged f s) true = 0 := by
  obtain ⟨v, -, e⟩ := judged_at o s f
  rw [e]; exact PMF.pure_apply_of_ne _ _ fun u => b (of_decide_eq_true u.symm).2.2.2
theorem last_step {z : Stand G} (hG : @Setup.Ok (Bad.of z.fallen) G) (o : Oracles) (f : Claim) (h : @Both.Inv (Bad.of z.fallen) G W w m) (ez : w.z = plainly z) (tl : Tally z) :
    fixed o (judged f w.S) true ≤ fixed o (stock false false (forging G f w.place) z) true := by
  let _ := Bad.of z.fallen
  obtain ⟨v, hv, e⟩ := judged_at o w.S f
  rw [e]
  by_cases u : (v ∧ KeyOnly.weight f.2.2.h ≤ 55) ∧ Stored w.S.log f.1 ∧ ¬ Excused w.S.log f.1 f.2.1 ∧ Budget w.S.log ∧ Capped w.S.log
  swap; · rw [decide_eq_false u]; simp
  obtain ⟨⟨j, key, sh⟩, hx, rfl, st⟩ := stored_at hG h u.2.1
  have fr := fresh_message hG h u.2.2.1
  obtain ⟨mu, hm⟩ : ∃ mu, fixed o (digest hash (f.1.pk (o (.a f.1.rho))) f.2.1) = .pure mu := ⟨_, rfl⟩
  refine (PMF.coe_le_one _ _).trans_eq (Eq.symm ?_)
  rw [forging]
  generalize w.place none f.1 = no at hx ⊢
  rw [ez] at hx fr
  have ct : z.Counts (.forged no f.2.1 f.2.2) := ⟨capped_at h ez tl u.2.2.2.2, fun y my => by cases hx.symm.trans my; rwa [corrupt_of] at st⟩
  simp only [stock, Stand.wins, if_pos ct, adversaryWins, show z.s.stored[no]? = _ from hx, Option.elim, fixed_map]
  show ((fixed o (verify hash (f.1.pk (o (.a f.1.rho))) f.2.1 f.2.2 >>= _)).map _) true = _
  rw [fixed_bind, show fixed o (verify hash (f.1.pk (o (.a f.1.rho))) f.2.1 f.2.2) = .pure v from hv, PMF.pure_bind, fixed_bind, hm, PMF.pure_bind]
  refine (congrArg (· true) ((PMF.pure_map ..).trans (congrArg _ ?_))).trans (PMF.pure_apply_self _)
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨u.1.1, fr⟩, u.1.2⟩
theorem sighted_lost (o : Oracles) (a : Guess G) (s : Seats W) (b : ¬ (Budget s.log ∧ Capped s.log)) : fixed o (sighted a s) true = 0 := by
  cases a <;> exact PMF.pure_apply_of_ne _ _ fun u => b (of_decide_eq_true u.symm).2
theorem sighted_ends {z : Stand G} (hG : @Setup.Ok (Bad.of z.fallen) G) (o : Oracles) (a : Guess G) (h : @Both.Inv (Bad.of z.fallen) G W w m) (ez : w.z = plainly z) (tl : Tally z) :
    fixed o (sighted a w.S) true ≤ fixed o (stock true false (naming G a w.place) z) true := by
  let _ := Bad.of z.fallen
  by_cases c : Budget w.S.log ∧ Capped w.S.log
  swap; · exact (sighted_lost o a _ c).trans_le zero_le
  have ct {y} {v : Win} (e : w.z.2.stored[v.place]? = some y) (n : y.1 ∉ G.corrupt) : z.Counts v :=
    ⟨capped_at h ez tl c.2, fun x mx => by rw [ez] at e; cases e.symm.trans mx; rwa [corrupt_of] at n⟩
  cases a with
  | key k x =>
    by_cases s : Stored w.S.log k
    swap; · exact (PMF.pure_apply_of_ne _ _ fun u => s (of_decide_eq_true u.symm).1.1).trans_le zero_le
    obtain ⟨⟨_, _, _⟩, e, rfl, n⟩ := stored_at hG h s
    rw [naming, stock, Stand.wins, if_pos (ct (by exact e) n)]
    rw [ez] at e
    simp only [adversaryWins, show z.s.stored[_]? = _ from e, Option.elim, Win.Stock, decide_true, Bool.and_true]
    exact pure_le (·.1.2)
  | modP i k x =>
    by_cases s : ¬ w.S.log.Corrupt i ∧ ∃ y ∈ (w.S.desk i).records, y.1 = k ∧ x = both fun c => (y.2.1 c).1
    swap; · exact (PMF.pure_apply_of_ne _ _ fun u => s (of_decide_eq_true u.symm).1).trans_le zero_le
    obtain ⟨y, e, p, n⟩ := kept_at (P := fun v => x = both fun c => (v c).1) h s
    rw [naming, stock, Stand.wins, if_pos (ct (by exact e) n)]
    rw [ez] at e
    simp only [adversaryWins, Win.Stock, decide_true, Bool.and_true]
    exact pure_le fun _ => ⟨y, e, p⟩
  | modQ i k x =>
    by_cases s : ¬ w.S.log.Corrupt i ∧ ∃ y ∈ (w.S.desk i).records, y.1 = k ∧ ∀ c, x c = (y.2.1 c).2
    swap; · exact (PMF.pure_apply_of_ne _ _ fun u => s (of_decide_eq_true u.symm).1).trans_le zero_le
    obtain ⟨y, e, p, n⟩ := kept_at (P := fun v => ∀ c, x c = (v c).2) h s
    rw [naming, stock, Stand.wins, if_pos (ct (by exact e) n)]
    rw [ez] at e
    simp only [adversaryWins, Win.Stock, decide_true, Bool.and_true]
    exact pure_le fun _ => ⟨y, e, p⟩

/-! ## Calls of the oracles -/
variable [Bad]
/-- One hash has one label, one set and one set of new parties. -/
theorem shaped_same (A : w.s.seen.Apart) {v S R l S' R' l'} (a : w.Shaped v S R l) (a' : w.Shaped v S' R' l') : l = l' ∧ S = S' ∧ R = R' := by
  cases l <;> cases l'
  · obtain ⟨_, o, H, t, -, rfl, rfl⟩ := a; obtain ⟨_, o', H', t', -, rfl, rfl⟩ := a'
    obtain ⟨e, -, -, -, n, -⟩ := t.across A t'
    rw [e, n]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, o, H, t, -⟩ := a; obtain ⟨_, _, n, -⟩ := a'; exact (t.ne_rid A n).elim
  · obtain ⟨_, o, H, t, -⟩ := a'; obtain ⟨_, _, n, -⟩ := a; exact (t.ne_rid A n).elim
  · obtain ⟨_, _, n, -, rfl, rfl⟩ := a; obtain ⟨_, _, n', -, rfl, rfl⟩ := a'
    rw [(Hashed.rid.inj (A.eq n n')).1]; exact ⟨rfl, rfl, rfl⟩
/-- No party seals on one hash under both labels. -/
theorem one_label (h : w.Inv m) (A : w.s.seen.Apart) {l l' v j x x'} (a : w.s.formed.lookup (l, v, j) = some x) (a' : w.s.formed.lookup (l', v, j) = some x') : l = l' :=
  (shaped_same A (h.records.shape _ _ _ _ a) (h.records.shape _ _ _ _ a')).1
theorem find_lookup {A C : Type} [BEq A] [LawfulBEq A] {L : List (A × C)} {P : A → Bool} {z} (h : L.find? (fun y => P y.1) = some z) : L.lookup z.1 = some z.2 := by
  induction L with
  | nil => cases h
  | cons y L ih =>
    rw [List.find?_cons] at h
    split at h
    · cases h; exact OnBytes.Core.lookup_at
    · rename_i n
      have pz : P z.1 := List.find?_some (p := fun y : A × C => P y.1) h
      exact (OnBytes.Core.lookup_ne fun e => by rw [e, n] at pz; cases pz).trans (ih h)
/-- Both sides find the same party under a number. -/
theorem who_same (h : w.Inv m) (A : w.s.seen.Apart) (v n) : w.B.who v n = w.s.who v n := by
  have fin {x y} (e : w.B.formed.find? (·.1.2.1 = v) = x) (e' : w.s.formed.find? (·.1.2.1 = v) = y)
      (u : x = none ∧ y = none ∨ ∃ a b, x = some a ∧ y = some b ∧ (if a.1.1 = .failed then a.2.seat.proc.t.parties else tagging a.2.seat.proc.t a.2.seat.proc.depth) = b.2.1 ∧
        a.2.seat.ring.new = b.2.2.new) : w.B.who v n = w.s.who v n := by
    obtain ⟨rfl', c⟩ | ⟨a, b, c, c', e₁, e₂⟩ := u
    · exact (congrArg (Option.bind · _) (e.trans rfl')).trans (congrArg (Option.bind · _) (e'.trans c)).symm
    · refine (congrArg (Option.bind · _) (e.trans c)).trans (Eq.trans ?_ (congrArg (Option.bind · _) (e'.trans c')).symm)
      show (Finset.filter (number a.2.seat.ring.new · = n) _).min = (Finset.filter (number b.2.2.new · = n) b.2.1).min
      rw [e₁, e₂]
  rcases e : w.B.formed.find? (·.1.2.1 = v) with _ | ⟨⟨l, v', j⟩, f⟩ <;> rcases e' : w.s.formed.find? (·.1.2.1 = v) with _ | z
  · exact fin e e' (.inl ⟨rfl, rfl⟩)
  · have mz := List.mem_of_find?_eq_some e'
    obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 ((h.seals.gave z.1.1 z.1.2.1 z.1.2.2).1 (by rw [Mid.Gave, h.seals.formed z mz]; rfl))
    exact absurd (List.find?_eq_none.1 e _ (OnBytes.Core.lookup_mem u)) (by simpa using List.find?_some e')
  · have u := find_lookup (P := fun k : Label × Dig × Party G => decide (k.2.1 = v)) e
    obtain ⟨x, u'⟩ := Option.isSome_iff_exists.1 ((h.seals.gave l v' j).2 (by rw [Books.Gave, u]; rfl))
    exact absurd (List.find?_eq_none.1 e' _ (OnBytes.Core.lookup_mem u')) (by simpa using List.find?_some e)
  have u := find_lookup (P := fun k : Label × Dig × Party G => decide (k.2.1 = v)) e
  obtain rfl : v' = v := by simpa using List.find?_some e
  obtain ⟨x, u'⟩ := Option.isSome_iff_exists.1 ((h.seals.gave l v' j).2 (by rw [Books.Gave, u]; rfl))
  obtain ⟨f', e₁, e₂⟩ := h.seals.ring _ _ u'
  cases u.symm.trans e₁
  have mz := h.seals.formed z (List.mem_of_find?_eq_some e')
  obtain ⟨⟨l', v₀, j'⟩, z⟩ := z
  obtain rfl : v₀ = v' := by simpa using List.find?_some e'
  obtain ⟨-, e₃, e₄⟩ := shaped_same A (h.records.shape _ _ _ _ u') (h.records.shape _ _ _ _ mz)
  refine fin e e' (.inr ⟨_, _, rfl, rfl, Eq.trans ?_ ((h.seals.among _ _ _ u u').trans e₃), e₂ ▸ e₄⟩)
  cases l
  exacts [if_neg nofun, if_pos rfl]
theorem ask_same (h : w.Inv m) (A : w.s.seen.Apart) (x : Spot G) : rights w.g (w.B.ask x) w.σ = .pure (w.s.askAt W w.g true true x, w.σ) := by
  have ch := h.static.chest
  cases x with
  | keyed y u =>
    rw [Mid.askAt, Mid.answer, eval_keyed _ _ _ rfl, ← ch]
    exact rights_keyed _ _ _ fun _ => ch ▸ h.names.unlocked.stocks h.static.stock _ _ _
  | streams y a => rw [stream_eq, ← ch]; exact rights_stream ..
  | draw y s =>
    rw [Books.ask, Mid.askAt, Mid.answer, ch]; simp only [Chest.ask, Moves.Vault.ask]; cases w.s.vault.fallen.find? _
    exacts [rights_base .., rights_cell ..]
  | nonce y i n | secret y i n =>
    rw [Books.ask, Mid.askAt, Mid.answer, ch]; simp only [Chest.ask, Moves.Vault.ask]; cases w.s.vault.draws.find? _
    · exact rights_base ..
    · dsimp only [Option.elim]; split_ifs <;> exact rights_cell ..
  | seeds y th i =>
    rw [Books.ask, Mid.askAt, Mid.answer, ch]; simp only [Chest.ask, Moves.Vault.ask]
    rcases e : w.s.vault.draws.find? _ with _ | z
    · exact rights_base ..
    dsimp only [Option.elim]; split_ifs
    · refine (rights_aid (.seedsOf ..)).trans ?_
      rw [show (Aid.seedsOf z.i z.s th).under false w.u = (Aid.seedsOf z.i z.s th).serve w.u from rfl, Aid.serve,
        if_pos (h.static.stock.fallen ▸ (h.static.fallen _).2 (h.static.draws z (List.mem_of_find?_eq_some e)))]
      exact PMF.pure_map ..
    · exact rights_cell ..
  | cover l y v n =>
    rw [Books.ask, Mid.askAt, Mid.answer]; simp only [Chest.ask, Moves.Vault.ask, who_same h A]
    rcases w.s.who v n with _ | i
    · exact rights_cell ..
    simp only [Option.bind_some]
    rcases e : w.B.pads.lookup (l, y, v, i) with _ | P
    · refine (rights_cell ..).trans (congrArg (fun u => PMF.pure (u, _)) ?_)
      split
      · rename_i z i' S e₁ e₂
        obtain ⟨_, e₃, e₄⟩ := Option.map_eq_some_iff.1 e₂
        cases e₄
        rw [if_neg fun u => ?_]; · rfl
        have := (h.seals.pads l y v i z.2).2 ⟨S, e₃, by rw [e₁, ← u.2.1], u.2.2⟩
        rw [e] at this; cases this
      · rfl
    · obtain ⟨S, e₁, e₂, e₃⟩ := (h.seals.pads l y v i P).1 e
      simp only [e₁, e₂, e₃, Option.map_some, and_self, if_true]; exact rights_pure ..
  | markHash v a n y =>
    rw [Books.ask, Mid.askAt, Mid.answer]; simp only [Chest.ask, Moves.Vault.ask, who_same h A]
    rcases w.s.who v a with _ | j
    · exact rights_cell ..
    rcases w.s.who v n with _ | i
    · exact rights_cell ..
    simp only [Option.bind_some]
    have found {z} (e : (w.s.formed.find? fun z => z.1.2 = (v, i)) = some z) : z.1.2.2 = i ∧ w.s.formed.lookup (z.1.1, v, i) = some z.2 ∧
        eval w.g (w.s.mark W i z.2.2 z.1.1 j false v) = mark w.g w.K i z.2.2 z.1.1 j false v := by
      have ez : z.1.2 = (v, i) := by simpa using List.find?_some e
      have mz := List.mem_of_find?_eq_some e
      exact ⟨congrArg Prod.snd ez, by rw [← ez]; exact h.seals.formed z mz, h.static.fits.mark (by have := (h.seals.inside z mz).2 j; rwa [ez] at this) ..⟩
    generalize e : (w.s.formed.find? fun z => decide (z.1.2 = (v, i))) = q
    rcases q with _ | z
    · rw [if_neg fun c => ?_]; · exact rights_cell ..
      obtain ⟨-, l, x, ex, -⟩ := (h.seals.left ..).1 c
      exact absurd (List.find?_eq_none.1 e ((l, v, i), x) (OnBytes.Core.lookup_mem ex)) (by simp)
    obtain ⟨ei, fz, mz⟩ := found e
    dsimp only; rw [ei]
    by_cases c : (v, j, i, y) ∈ w.B.left
    · obtain ⟨fr, l, x, ex, mt, ey⟩ := (h.seals.left ..).1 c
      rw [if_pos c]
      refine (rights_cell ..).trans (congrArg (fun u => PMF.pure (u, _)) ?_)
      obtain rfl : l = z.1.1 := one_label h A ex fz
      obtain rfl : x = z.2 := Option.some.inj (ex.symm.trans fz)
      rw [if_pos ⟨trivial, fr, mt⟩, eval_bind, mz, if_pos ey]; rfl
    · rw [if_neg c]
      refine (rights_cell ..).trans (congrArg (fun u => PMF.pure (u, _)) ?_)
      split_ifs with fr
      · rw [eval_bind, mz, if_neg fun ey => c ((h.seals.left ..).2 ⟨fr.2.1, _, _, fz, fr.2.2, ey⟩)]; rfl
      · rfl
  | _ => exact rights_base ..
theorem more_same (g : Fix G) (c : Chest G) (x : More G) (σ : Under G) : rights g (c.more extra x) σ = .pure (eval g (c.more peek x), σ) := by
  obtain ⟨d, z, u, used⟩ := σ
  cases x with
  | context => exact PMF.pure_map ..
  | half k y => rw [Chest.more, Chest.more]; obtain ⟨k | n, y⟩ := c.ring.point true k y <;> exact PMF.pure_map ..
  | coins =>
    rw [Chest.more, Chest.more]; cases c.vault.draws.find? _
    · exact PMF.pure_map ..
    · dsimp only [Option.elim]; split_ifs <;> exact PMF.pure_map ..
  | pad =>
    rw [Chest.more, Chest.more]; cases c.route _
    · exact PMF.pure_map ..
    · dsimp only [Option.elim]; rw [Chest.late, Chest.late]; cases c.lates.lookup _ <;> exact PMF.pure_map ..
  | source => rw [Chest.more, Chest.more]; cases c.wides.lookup _ <;> exact PMF.pure_map ..
  | wide => rw [Chest.more, Chest.more]; cases c.wides.find? _ <;> exact PMF.pure_map ..
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
