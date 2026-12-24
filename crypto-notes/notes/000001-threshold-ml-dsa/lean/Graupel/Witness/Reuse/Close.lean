import Graupel.Proof.Top.LiveLast
import Graupel.Witness.Reuse.Open
/-! # Graupel: step W3 of one signing run in the variant gives z = y + c s1 when the lock opens with all noise inside the margins of decoding -/
noncomputable section
namespace Graupel.Reuse
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} {F : Primitives E} {T N n ρ : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans}
  {t : Task} {rid view : Digest} {x : Bodies} {I : Finset Attempt} {msg : Bytes}

/-! ## An attempt that opens -/
variable (F g) in
/-- The scene of attempt a, as sceneOf. -/
def sceneAt (κ : Keys) (t : Task) (r : Record) (state : Party → State E) (a : Attempt) (y : Rounded × Fin 8192 × Pick)
    (v' : Fin P4) (kept : Party → Kept E) (α : Streams) (view : Digest) : Scene E :=
  ⟨κ, t.signers, fun j => (state j).secrets, kept, α, r.rid, view, F.hash (.values view r.values), a, y.1, y.2.1, y.2.2.2, v',
    fun j => g (.lockMatrix r.rid a y.2.2.1 (lockTag j v'))⟩
variable (F g) in
def OpensAt (κ : Keys) (t : Task) (r : Record) (state : Party → State E) (run : ℕ) (a : Attempt) : Prop :=
  ∃ y ∈ r.picks a, ∃ v' ∈ r.values a, ∃ kept α view, let s := sceneAt F g κ t r state a y v' kept α view
    (∀ j ∈ t.signers, (kept j).block = s.block ∧
      ∃ live, (state j).run run = .told t r.rid view live ∧ live a = some (kept j, y.2.2)) ∧ s.Accepted ∧ s.Quiet F
theorem sure_opensIn (κ t r) (state : Party → State E) (run a) :
    Sure g (opensIn F κ t r state run a) (· ↔ OpensAt F g κ t r state run a) := by
  unfold opensIn
  split
  · rename_i wt k ct c v' e e'
    refine Sure.next (sure_each_eq fun _ => sure_ask _) (sure_pure.2 ⟨fun u => ⟨_, e, _, e', u⟩, ?_⟩)
    rintro ⟨y, m, v, m', u⟩
    cases e.symm.trans m
    cases e'.symm.trans m'
    exact u
  · rename_i no
    exact ⟨False.elim, fun ⟨⟨wt, k, ct, c⟩, m, v, m', _⟩ => no wt k ct c v m m'⟩
/-- The response that honest shares give, when the lock opens with all noise inside the margins of decoding. -/
theorem combined_z {s : Scene E} {ct shares pk S rid a y} (named : (pk, S, rid, a, y) = (s.κ.table.pk, s.S, s.rid, s.a, s.w, s.k, ct, s.c))
    (h : s.Formed F T N) (k : s.Sound T N C) (right : s.v' = s.value)
    (acc : s.Accepted) (quiet : s.Quiet F)
    (sent : ∀ j ∈ s.S, (shares j).1 = s.lockShare F j ∧ (shares j).2 = s.responseShare F j + g (.zMask s.rid s.a j (s.unlock F j))) :
    (combined g pk S rid a y shares).z = ∑ j ∈ s.S, (s.kept j).y + scale s.c (modq s.κ.s.1) + offset s.k := by
  cases named
  have lock : ∑ i ∈ s.S, (shares i).1 = ∑ i ∈ s.S, s.lockShare F i := sum_congr rfl fun j m => (sent j m).1
  have sum : ∑ j ∈ s.S, ((shares j).2 - if j ∈ s.S then
      g (.zMask s.rid s.a j (Live.decodeString s.S j (∑ i ∈ s.S, (shares i).1))) else 0) = ∑ j ∈ s.S, s.responseShare F j :=
    sum_congr rfl fun j m => by rw [if_pos m, lock, lock_decodes h k quiet right acc j m, (sent j m).2, add_sub_cancel_right]
  delta combined
  dsimp only
  rw [sum, response_decodes h k quiet]
theorem step_closes {s : State E} {keys live} {v : ByAttempt (Fin P4)} (run : s.run ρ = .told t rid view live) (alive : s.Alive rid)
    (ok : On (fun a => (live a).isSome) v) : Sure (answers F g keys) (step s ρ (.values v)) fun y => y.2 = s.put ρ .idle := by
  unfold step; simp only [run]; rw [if_neg (not_not.2 alive), if_neg (not_not.2 ok)]
  exact sure_skip fun _ => sure_map.2 (sure_all _ fun _ => rfl)

/-! ## The state after step W2 -/
variable (F g T N) in
/-- The states after steps W1 and W2 of run ρ, from the states before, and what the coordinator holds. -/
structure ToldAt (D : Dealt) (ρ : ℕ) (t : Task) (rid : Digest) (blocks : List E.Block) (u : Party → Seed) (I : Finset Attempt)
    (msg : Bytes) (before : Party → State E) (r : Record) (after : Party → State E) (view : Digest) : Prop where
  named : r.rid = rid
  state : ∀ j ∈ t.signers, after j = (before j).put ρ (.told t rid view fun a =>
    ((if a ∈ I then (made F T N g D t rid blocks u j a).map (·.1) else none).bind fun k => (r.picks a).map (k, ·.2.2)))
  values : ∀ a, r.values a = (r.picks a).map fun y => Fin.ofNat P4 (((∑ j ∈ t.signers,
    (((if a ∈ I then (made F T N g D t rid blocks u j a).map (·.1) else none).map fun k =>
      valueOf F (D.state E T N j).secrets t.signers view a (k, y.2.2)).getD 0)).val + 2 ^ 7) / 2 ^ 8)
  out : ∀ a ∉ I, r.picks a = none
  picks : ∀ a ∈ I, ∀ b ∈ blocks[a.val / 7]?, let y := ∑ j ∈ t.signers, maskedW F (D.state E T N j).secrets t.signers (u j) rid a b
    r.picks a = (offsetOf g D.table.A (digestOf g D.table.pk msg) y).map (y, ·)
variable {κ : Keys} {a₀ : Fin (T - 1) → RQ} {K : Party × Party → Key} {r : Record} {before after : Party → State E}
  {blocks : List E.Block} {u : Party → Seed}
/-- The scene of a live attempt is well formed, and the coordinator's values come from it, as Told.scene. -/
theorem ToldAt.scene (h : ToldAt F T N g (dealtBy F T N κ a₀ K) ρ t rid blocks u I msg before r after view)
    (secrets : ∀ j ∈ t.signers, (before j).secrets = dealt F T N κ a₀ K j) (many : T ≤ #t.signers)
    (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) {a y v' α} (pick : r.picks a = some y)
    (eb : blocks[a.val / 7]? = some (E.eval κ.table α)) {k : Party → Kept E}
    (hk : ∀ j ∈ t.signers, k j = keptOf F (dealt F T N κ a₀ K j) t.signers (u j) rid a (E.eval κ.table α)) :
    let s := sceneAt F g κ t r after a y v' k α view
    s.Formed F T N ∧ (∀ j ∈ s.S, s.p j = dealt F T N κ a₀ K j) ∧
      offsetOf g κ.table.A (digestOf g κ.table.pk msg) s.w = some (s.k, y.2.2.1, s.c) ∧
      ((∀ i, E.valueAt i = E.ctValue) → r.values a = some (Fin.ofNat P4 (((∑ j ∈ s.S, s.valueShare F j).val + 2 ^ 7) / 2 ^ 8))) := by
  obtain rfl := h.named
  intro s
  have p j (m : j ∈ t.signers) : s.p j = dealt F T N κ a₀ K j := (congrArg State.secrets (h.state j m)).trans (secrets j m)
  have p' j (m : j ∈ t.signers) : ((dealtBy F T N κ a₀ K).state E T N j).secrets = s.p j := (p j m).symm
  have table j (m : j ∈ t.signers) : (s.p j).table = s.κ.table := by rw [p j m]; rfl
  have id j (m : j ∈ t.signers) : (s.p j).id = j := by rw [p j m]; rfl
  have inside : a ∈ I := by_contra fun n => by rw [h.out a n] at pick; cases pick
  have picks := h.picks a inside _ eb
  have ek j (m : j ∈ t.signers) : s.kept j = keptOf F (s.p j) s.S (u j) s.rid s.a s.block := by rw [p j m]; exact hk j m
  have string j (m : j ∈ t.signers) : (s.kept j).string = u j := congrArg Kept.string (ek j m)
  have wide j (m : j ∈ t.signers) : modq (nonceShare F (s.p j) s.S (u j) s.rid s.a s.block).1 = s.wide F j := by
    simp only [nonceShare, Scene.wide, ← string j m, coin_eq (id j m)]
  have narrow j (m : j ∈ t.signers) : modq (nonceShare F (s.p j) s.S (u j) s.rid s.a s.block).2 = s.narrow F j := by
    simp only [nonceShare, Scene.narrow, ← string j m, coin_eq (id j m)]
  have y1 j (m : j ∈ t.signers) : (s.kept j).y = s.wide F j := (congrArg Kept.y (ek j m)).trans (wide j m)
  dsimp only at picks
  rw [pick] at picks
  obtain ⟨z, found, ey⟩ := Option.map_eq_some_iff.1 picks.symm
  have ew : ∑ j ∈ t.signers, maskedW F ((dealtBy F T N κ a₀ K).state E T N j).secrets t.signers (u j) r.rid a s.block = s.w :=
    congrArg Prod.fst ey
  refine ⟨⟨⟨a₀, K, p⟩, many, fun j m => (good j m).1, y1, ew.symm.trans (sum_congr rfl fun j m => ?_)⟩, p, ?_, ?_⟩
  · rw [p' j m, y1 j m, ← wide j m, ← narrow j m, ← table j m]; rfl
  · rw [← ew]; exact found.trans (congrArg some (congrArg Prod.snd ey))
  · intro same
    rw [h.values a, pick, Option.map_some]
    refine congrArg (fun v : ValueShare => some (Fin.ofNat P4 ((v.val + 2 ^ 7) / 2 ^ 8))) (sum_congr rfl fun j m => ?_)
    rw [if_pos inside, made, eb, Option.map_some, Option.map_some, Option.map_some, Option.getD_some, committed_kept, p' j m]
    exact (congrArg (fun k => valueOf F (s.p j) s.S s.view s.a (k, y.2.2.1, s.c)) (ek j m).symm).trans
      (valueOf_eq (s := s) (table j m) (id j m) (congrArg Kept.block (ek j m)) same)

/-! ## Step W3 -/
variable (F g T N) in
/-- The first part of the nonce that the signers share for attempt a. -/
def nonceOf (D : Dealt) (t : Task) (rid : Digest) (blocks : List E.Block) (u : Party → Seed) (a : Attempt) : Vec 5 Fq :=
  ∑ j ∈ t.signers, ((made F T N g D t rid blocks u j a).map (·.1.y)).getD 0
theorem plays_closeCut {w : ConfOf F T N stepCut} {cmd}
    (h : ToldAt F T N g (dealtBy F T N κ a₀ K) ρ t rid blocks u I msg before r w.state view)
    (sh : ShapeOf κ.table C n cmd w.log) (small : n ≤ 2 ^ 29) (batch : Live.Batch F T N g (dealtBy F T N κ a₀ K) t rid x blocks u)
    (secrets : ∀ j ∈ t.signers, (before j).secrets = dealt F T N κ a₀ K j) (alive : ∀ j ∈ t.signers, (before j).Alive rid)
    (has : ∀ a ∈ I, ∀ j ∈ t.signers, (made F T N g (dealtBy F T N κ a₀ K) t rid blocks u j a).isSome)
    (few : #C < T) (most : N ≤ 128) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
    (exact : Proof.Two.Up.Setup.Exact (setup E T N C) κ.below) (alike : E.Alike) {a} (opens : OpensAt F g κ t r w.state ρ a) :
    PlaysOf g (closeRun F T N stepCut ρ κ.table.pk t r) w fun z => ShapeOf κ.table C (n + 128) cmd z.2.log ∧
      (∀ j ∈ t.signers, z.2.state j = (before j).put ρ .idle) ∧ ∃ p ∈ r.picks a, ∃ σ ∈ z.1 a,
        σ.z = nonceOf F T N g (dealtBy F T N κ a₀ K) t rid blocks u a + scale p.2.2.2 (modq κ.s.1) + offset p.2.1 := by
  obtain rfl := h.named
  obtain ⟨y, pick, v', value, k, α, view', live, acc, quiet⟩ := opens
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  have inside : a ∈ I := by_contra fun n => by rw [h.out a n] at pick; cases pick
  have run j (m : j ∈ t.signers) : State.run (w.state j) ρ = _ := (congrArg (State.run · ρ) (h.state j m)).trans (update_self ..)
  obtain ⟨b, eb⟩ : ∃ b, blocks[a.val / 7]? = some b :=
    Option.isSome_iff_exists.1 (by simpa only [made, Option.isSome_map] using has a inside j₀ m₀)
  have told j (m : j ∈ t.signers) : view' = view ∧ k j = keptOf F (dealt F T N κ a₀ K j) t.signers (u j) r.rid a b := by
    obtain ⟨l, run', e⟩ := (live j m).2
    obtain ⟨-, -, ev, el⟩ := Run.told.inj (run'.symm.trans (run j m))
    rw [el] at e
    dsimp only at e
    rw [show r.picks a = some y from pick, if_pos inside, made, eb, Option.map_some, Option.map_some, committed_kept] at e
    exact ⟨ev, (congrArg Prod.fst (Option.some.inj e)).symm⟩
  obtain rfl := (told j₀ m₀).1
  obtain rfl : b = E.eval κ.table α := (congrArg Kept.block (told j₀ m₀).2).symm.trans (live j₀ m₀).1
  obtain ⟨formed, p, found, values⟩ := h.scene (C := C) (v' := v') secrets many good pick eb fun j m => (told j m).2
  have sound : (sceneAt F g κ t r w.state a y v' k α view').Sound T N C :=
    ⟨few, most, exact, batch.passes _ (List.mem_of_getElem? eb), (offsetOf_spec found).1, alike⟩
  have right : v' = (sceneAt F g κ t r w.state a y v' k α view').value :=
    (Option.some.inj (value.symm.trans (values alike.value))).trans (value_decodes formed sound quiet)
  have alive' j (m : j ∈ t.signers) : State.Alive (w.state j) r.rid := by rw [h.state j m]; exact alive j m
  have listed j (m : j ∈ t.signers) : On (fun b => ((if b ∈ I then (made F T N g (dealtBy F T N κ a₀ K) t r.rid blocks u j b).map (·.1)
      else none).bind fun k => (r.picks b).map (k, ·.2.2)).isSome) r.values := fun b => by
    rw [h.values b]
    by_cases n : b ∈ I
    · obtain ⟨v, ev⟩ := Option.isSome_iff_exists.1 (has b n j m)
      dsimp only
      rw [if_pos n, ev]; cases r.picks b <;> simp
    · simp [h.out b n]
  unfold closeRun
  refine (round_messageOf sh (by omega) (fun j m => (good j m).2) fun j m => ⟨_, rfl, agrees_cut.sure
    (Sure.and (step_responses (run j m) (alive' j m) (listed j m)) (step_closes (run j m) (alive' j m) (listed j m)))
    fun _ _ _ _ => nofun⟩).bind ?_
  rintro ⟨z, w'⟩ ⟨sh', yes, -, -⟩
  refine Sure.mono (playsOf_asks (sure_each_eq (v := fun b => (r.picks b).map fun c =>
    combined g κ.table.pk t.signers r.rid b c fun j => (responsesIn (z j) b).getD 0) fun b => ?_) w') ?_
  · cases r.picks b
    exacts [rfl, Sure.image (sure_combine ..)]
  rintro ⟨σ, _⟩ ⟨eσ, rfl⟩
  dsimp only at eσ sh' yes ⊢
  refine ⟨sh', fun j m => ?_, y, pick, _, (congrFun eσ a).trans (by rw [show r.picks a = some y from pick]; rfl), ?_⟩
  · obtain ⟨_, -, ⟨-, e⟩, -⟩ := yes j m
    refine e.trans ?_
    rw [h.state j m]; exact put_put ..
  have nonce : nonceOf F T N g (dealtBy F T N κ a₀ K) t r.rid blocks u a = ∑ j ∈ t.signers, (k j).y := by
    refine sum_congr rfl fun j m => ?_
    rw [made, eb, Option.map_some, Option.map_some, Option.getD_some, committed_kept, (told j m).2]; rfl
  rw [nonce]
  refine (combined_z (ct := y.2.2.1) rfl formed sound right acc quiet fun j m => ?_).trans (by dsimp only [sceneAt])
  obtain ⟨_, e', ⟨e, -⟩, -⟩ := yes j m
  have table : ((sceneAt F g κ t r w.state a y v' k α view').p j).table = κ.table := by rw [p j m]; rfl
  have id : ((sceneAt F g κ t r w.state a y v' k α view').p j).id = j := by rw [p j m]; rfl
  have := responseOf_eq (F := F) (g := g) (ct := y.2.2.1) table id (live j m).1 alike rfl
  have kept : (if a ∈ I then (made F T N g (dealtBy F T N κ a₀ K) t r.rid blocks u j a).map (·.1) else none) = some (k j) := by
    rw [if_pos inside, made, eb, Option.map_some, Option.map_some, committed_kept, (told j m).2]; rfl
  rw [show z j = _ from e', show _ = _ from e]
  dsimp only [responsesIn]
  rw [kept, show r.picks a = some y from pick, show r.values a = some v' from value]
  exact this
end Graupel.Reuse
