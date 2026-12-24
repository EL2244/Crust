import Gyre.Party.Proof.SeedTie
import Common.Tools.Mean
/-! # Exact: on a whole table, the code's game is the left game -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Finset Member
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
variable {p : Setup} (κ : Fixed) (g : Table) (s : Pt → Seed32) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (wide : Bool)
  (ids links : Fin p.N → Seed)

abbrev Mach := machine (Party.oracles κ (merge g s)) H E Ends wide
def unlink (x : ℕ × Share) : ℕ × Share := (x.1, { x.2 with link := [] })
structure ProcTie (c : Committee) (x : ℕ × Job × Member) (y : Drawn.Proc p) (a : Bytes × Bytes) : Prop where
  (party : y.party = x.1) (job : y.job = x.2.1) (member : y.member = ers x.2.2) (honest : Honest p x.1) (me : x.2.2.me = x.1)
  (link : x.2.2.link = lk links x.1) (fit : Fit x.2.2) (who : x.2.2.task.who = c) (hedge : x.2.2.hedge = a.2 ∧ a.2.length = 64)
  (waits : ∀ b, x.2.2.phase = .hello b → b = a.1 ∧ b.length = 64)
  (dealt : (∀ b, x.2.2.phase ≠ .hello b) → x.2.2.seed = List.ofFn y.wallet.seed ∧ Dealt s y.wallet (x.2.2.seed ++ (x.2.2.batch.sid ++ word x.1)))
structure Tie (r : Party.State (Mach κ g s H E Ends wide)) (u : Drawn.State p × Ghost) : Prop where
  (linked : u.1.linked = r.linked) (record : u.1.record = r.record) (approved : u.1.approved = r.approved) (disk : u.1.disk = r.disk.map unlink)
  (kem : u.1.vault.kem = fun i => whole s .kem (inp (List.ofFn (links i))))
  (coins : ∀ c ∈ r.record, c.keys.length = p.N ∧ Linked κ g s links c u.1.vault)
  (len : u.1.procs.length = r.procs.length ∧ u.2.length = r.procs.length)
  (procs : ∀ (n : ℕ) x, r.procs[n]? = some x → ∃ c ∈ r.record, ∃ y ∈ u.1.procs[n]?, ProcTie s links c x y (u.2.getD n ([], [])))
  (stores : ∀ x ∈ r.disk, Honest p x.1)
variable {κ g s H E Ends wide ids links} {r : Party.State (Mach κ g s H E Ends wide)} {u : Drawn.State p × Ghost}
theorem find_unlink (D : List (ℕ × Share)) (P : ℕ × Share → Bool) (h : ∀ x, P (unlink x) = P x) : ((D.map unlink).find? P).map (·.2) =
    ((D.find? P).map (·.2)).map fun h : Share => { h with link := [] } := by
  rw [List.find?_map, show P ∘ unlink = P from funext h, Option.map_map, Option.map_map]; rfl
theorem take_ers (z : Member) (held : Option Share) : (ers z).takeShare (held.map fun h : Share => { h with link := [] }) =
    ((z.takeShare held).1.map fun s => ({ s.1 with link := [] }, s.2), ers (z.takeShare held).2) := by
  cases held <;> rfl
theorem Tie.stored (T : Tie κ g s H E Ends wide links r u) (i name) : u.1.stored i name = (r.stored i name).map fun h : Share => { h with link := [] } := by
  unfold Drawn.State.stored; rw [T.disk]; exact find_unlink _ _ fun _ => rfl
theorem Tie.first (T : Tie κ g s H E Ends wide links r u) (i) : (u.1.disk.find? (·.1 = i)).map (·.2) =
    ((r.disk.find? (·.1 = i)).map (·.2)).map fun h : Share => { h with link := [] } := by
  rw [T.disk]; exact find_unlink _ _ fun _ => rfl
theorem waits_ers {x : Member} : Waits (ers x) ↔ Waits x := by unfold Waits ers; cases x.phase <;> simp [plain]
theorem opening_ers (O n) (x : Member) (b) : opening O n (ers x) b = opening O n x b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => cases b; rfl; unfold opening; simp only [ih]; rfl
theorem opens_ers (O) (x : Member) (b) : opens O (ers x) b = opens O x b := by
  unfold opens; rw [opening_ers]; unfold ers; cases x.phase <;> rfl
abbrev Next (x : Move) (u : Drawn.State p × Ghost) (v : Seed) (e : Draw p)
    (a : Except Abort Bytes × Party.State (Mach κ g s H E Ends wide)) : Prop :=
  let d := taken κ g wide ids links s x u.1 u.2 v e; let y := apply κ g H E Ends wide ids x u.1 d
  a.1 = y.1 ∧ Tie κ g s H E Ends wide links a.2 (y.2, ghost u.1 y.2 u.2 d)
theorem ghost_same {a b : Drawn.State p} {gh d} (h : b.procs.length = a.procs.length) : ghost a b gh d = gh := if_neg (by omega)
theorem deliver_tie (T : Tie κ g s H E Ends wide links r u) (n b v e) {x} (hb : ¬ 2 ^ 62 ≤ b.length) (hx : r.procs[n]? = some x) :
    let y := x.2.2.step (Party.oracles κ (merge g s)) H E Ends (some (identity p κ ids x.1 [])) b
    let z := y.2.takeShare ((r.disk.find? (·.1 = x.1)).map (·.2))
    Next (ids := ids) (links := links) (.deliver n b) u v e
      (z.1.elim y.1 (pure ·.2), { r with procs := r.procs.set n (x.1, x.2.1, z.2), disk := r.disk ++ z.1.toList.map (x.1, ·.1) }) := by
  obtain ⟨c, hc, y, hy, t⟩ := T.procs n x hx
  obtain ⟨i, job, x⟩ := x; obtain ⟨i', job', x', w⟩ := y
  obtain ⟨rfl, rfl, rfl⟩ : i' = i ∧ job' = job ∧ x' = ers x := ⟨t.party, t.job, t.member⟩
  obtain ⟨cl, lc⟩ := T.coins c hc
  have hy' : u.1.procs[n]? = some _ := hy
  generalize hd : taken κ g wide ids links s (.deliver n b) u.1 u.2 v e = d
  have dh : List.ofFn (hdg d) = (realS κ g s).hedge x.hedge ((x.calls + 1) % 2 ^ 64) := by
    show _ = List.ofFn ((merge g s).at .hedge _)
    rw [at_eq _ _ (by have := t.hedge; dsimp only at this; simp only [List.length_append, word_len, this.1, this.2]; norm_num), t.hedge.1, ← hd]
    simp only [hdg, taken, place, if_neg hb, hy', Option.bind_some, Option.elim]; rfl
  have ds (y) : d (.sign y) = s (.sign, inp (ck κ g ids i' ++ List.ofFn (hdg d) ++ List.ofFn y), false) := by
    simp only [← hd, hdg, taken, place, if_neg hb, hy', Option.bind_some, Option.elim]
  have dk : ∀ bs, x.phase = .hello bs → ∀ B ∈ opens (base κ g) x b, List.ofFn (d .session) = (realS κ g s).sessionSeed bs B.sid x.me ∧
      Dealt s { w with keys := fun l => d (.key l), coins := fun l => d (.coin l), seed := d .session } (List.ofFn (d .session) ++ (B.sid ++ word i')) ∧
      B.sid.length = 64 := fun bs hp B hB => by
    have hl : B.sid.length = 64 := by
      simp only [opens, hp] at hB; obtain ⟨_, h⟩ := opening_batch hB; exact batchOf_sid (digest_len κ g) h
    have hB' : opens (base κ g) (ers x) b = some B := (opens_ers ..).trans hB
    refine ⟨?_, fun l => ?_, hl⟩
    · show _ = List.take 32 (List.ofFn ((merge g s).at .sessionSeed (bs ++ B.sid ++ word x.me)))
      rw [at_eq _ _ (by simp [word_len, hl, (t.waits bs hp).2]), t.me, List.append_assoc, (t.waits bs hp).1, ← hd]
      simp only [taken, place, if_neg hb, hy', Option.bind_some, Option.elim, hB', Option.map_some]; exact (half_glue ..).symm
    · simp only [← hd, taken, place, if_neg hb, hy', Option.bind_some, Option.elim, hB', Option.map_some, and_self]
  let w' : Wallet p := if Waits (ers x) then { w with keys := fun l => d (.key l), coins := fun l => d (.coin l), seed := d .session } else w
  have who : x.task.who = c := t.who
  have key := step_rel (O := base κ g) (S := realS κ g s) (S' := drawnS κ g c u.1.vault i' w' fun y => d (.sign y)) (H := H) (E := E) (Ends := Ends)
    (id := identity p κ ids i' []) (id' := mine κ ids i') t.fit
    ⟨t.fit.kind, digest_len κ g, signs_of (by rw [← dh]; simp) (dh ▸ ds), t.link ▸ kem_of t.honest T.kem,
      by rw [who, t.link]; exact links_of t.honest cl lc, rfl⟩ b (fun hp => by
      have : ¬ Waits (ers x) := fun h => let ⟨b, h⟩ := waits_ers.1 h; hp b h
      rw [who, t.me]; simp only [w', if_neg this]
      exact keys_of cl (by rw [(t.dealt hp).1]; simp) (t.fit.dealt hp).2.2 (t.dealt hp).2) fun bs hp B hB => by
      obtain ⟨a1, a2, a3⟩ := dk bs hp B hB
      rw [who, ← a1, t.me]; simp only [w', if_pos (waits_ers.2 ⟨bs, hp⟩)]; exact keys_of cl (by simp) a3 a2
  rw [real_put]
  unfold Next; rw [hd]; simp only [apply, if_neg hb, hy', Option.elim]
  rw [show (ers x).task.who = c from who, drawn_put, T.first]
  generalize x.step (put _ _) H E Ends _ b = A at key ⊢
  generalize (ers x).step (put _ _) H E Ends _ b = A' at key ⊢
  obtain ⟨l, z⟩ := A; obtain ⟨l', z'⟩ := A'
  obtain ⟨rfl, ⟨e1, e2⟩, f1, f2, -, f3, f4, f5, -, f6⟩ := key
  dsimp only at *
  have seed : (∀ b, z.phase ≠ .hello b) → z.seed = List.ofFn w'.seed ∧ Dealt s w' (z.seed ++ (z.batch.sid ++ word i')) := fun hz => by
    revert f6; split
    · rename_i bs B hp hB; rintro ⟨-, rfl, e⟩; obtain ⟨a1, a2, -⟩ := dk bs hp _ hB
      simp only [w', if_pos (waits_ers.2 ⟨bs, hp⟩), e, ← a1]; exact ⟨trivial, a2⟩
    · rename_i bs hp _; exact fun h => absurd (h.1.trans hp) (hz _)
    · rename_i h1 h2; rintro ⟨-, e, e'⟩
      have hp : ∀ b, x.phase ≠ .hello b := fun b' hp => by cases o : opens (base κ g) x b; exact h2 _ hp o; exact h1 _ _ hp o
      simp only [w', if_neg fun h => let ⟨b, h⟩ := waits_ers.1 h; hp b h, e, e']; exact t.dealt hp
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  rw [ghost_same (by simp)]
  rw [take_ers]
  have tz (held) : (z.takeShare held).2 = { z with stored := none } := rfl
  simp only [tz]
  generalize (z.takeShare _).1 = o
  refine ⟨?_, T.linked, T.record, T.approved, ?_, T.kem, T.coins, by simpa using T.len, fun m y hm => ?_, fun y hy => ?_⟩
  · have : l = patch (List.ofFn w'.seed) l' := by
      rw [e1]; unfold patch; split; rw [(seed fun b h => by obtain ⟨r, h', -⟩ := e2 ‹_›; simp [h] at h').1]; rfl
    subst this; cases o <;> rfl
  · rw [T.disk]; refine Eq.trans ?_ (List.map_append (f := unlink) ..).symm; cases o <;> rfl
  · by_cases c' : n = m
    · subst c'; rw [List.getElem?_set_self lt] at hm; cases hm
      refine ⟨c, hc, _, List.getElem?_set_self (T.len.1 ▸ lt), rfl, rfl, rfl, t.honest, f4.trans t.me, f5.trans t.link,
        ⟨f1.kind, fun h => ⟨{ (f1.dealt h).1 with }, (f1.dealt h).2⟩⟩, f3 ▸ who, f2 ▸ t.hedge, fun b' hp => ?_, seed⟩
      revert f6; split
      · exact fun h => absurd hp (h.1 _)
      · exact fun h => t.waits b' (h.1.symm.trans hp)
      · exact fun h => absurd hp (h.1 _)
    · rw [List.getElem?_set_ne c'] at hm; simp only [Option.mem_def, List.getElem?_set_ne c']; exact T.procs m y hm
  · rcases List.mem_append.1 hy with h | h
    · exact T.stores y h
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; exact t.honest
theorem Tie.same (T : Tie κ g s H E Ends wide links r u) {x v e a} (h : apply κ g H E Ends wide ids x u.1 (taken κ g wide ids links s x u.1 u.2 v e) = (a, u.1)) :
    Next (ids := ids) (links := links) x u v e (a, r) := by unfold Next; dsimp only; rw [h, ghost_same rfl]; exact ⟨rfl, T⟩
theorem join_ers {O : Oracles} {S S' : Keyed} {a a' : Identity} {task i link v} (held : Option Share) (h0 : a'.vk = a.vk)
    (h1 : S'.nonce [] [] (task.name O) = S.nonce link v (task.name O)) (h2 : S'.spareSeed [] [] (task.name O) = S.spareSeed link v (task.name O))
    (h3 : S'.linkKemSeed [] = S.linkKemSeed link) (h4 : S'.hedgeSeed = fun _ _ _ => []) (h5 : S'.batchSeed = fun _ _ _ => [])
    (h6 : Signs O S S' { a with fresh := S.hedge (S.hedgeSeed link v (task.name O)) 0 } { a' with fresh := S'.hedge [] 0 })
    (len : ∀ k b, (O.digest k b).length = 64) :
    join (put O S') a' task i [] (held.map fun h : Share => { h with link := [] }) [] =
      (join (put O S) a task i link held v).map fun y => (ers y.1, y.2) := by
  unfold join; dsimp only
  rw [apply_ite (Option.map _)]
  refine if_congr (and_congr Iff.rfl (and_congr Iff.rfl (and_congr (by rw [h0]) (and_congr (by rw [h3]) ?_)))) ?_ rfl
  swap; rw [show task.name (put O S') = task.name O from rfl, show task.name (put O S) = task.name O from rfl, h1, h2, h4, h5,
    h6 _ (helloText (put O S') _ _ _) (len ..)]; swap
  · cases task.sharing <;> cases held <;> simp
    exact fun _ _ _ => Iff.rfl
  · cases task.sharing <;> cases held <;> rfl
theorem join_tie (T : Tie κ g s H E Ends wide links r u) {i job c} (v e) (hc : r.record = some c) (hi : Honest p i ∧ r.procs.length < p.procs) :
    let held : Option Share := match job with | .keygen => (r.disk.find? (·.1 = i)).map (·.2) | .sign name .. => r.stored i name
    Next (ids := ids) (links := links) (.join i job) u v e (((Mach κ g s H E Ends wide).join (identity p κ ids i []) c job i (lk links i) held
      (List.ofFn v)).elim (throw .outOfTurn, r) fun y => (pure y.2, { r with procs := r.procs ++ [(i, job, y.1)] })) := by
  intro held
  have hh : heldBy u.1 i job = held.map fun h : Share => { h with link := [] } := by cases job; exact T.first i; exact T.stored ..
  have hs : (heldBy u.1 i job).map (·.sharing) = held.map (·.sharing) := by rw [hh, Option.map_map]; rfl
  have hc' : u.1.record = some c := T.record.trans hc
  have hi' : Honest p i ∧ u.1.procs.length < p.procs := ⟨hi.1, T.len.1 ▸ hi.2⟩
  unfold Next; generalize hd : taken κ g wide ids links s (.join i job) u.1 u.2 v e = d
  simp only [apply, hc', Option.elim, if_pos hi', hs]
  rw [hh]
  generalize ht : job.task c wide (held.map (·.sharing)) = task
  have bl : (lk links i ++ List.ofFn v ++ task.name (base κ g)).length < 2 ^ 64 := by simp [lk_len, Task.name, digest_len]
  have dv : (∀ b, d (.spare b) = s (.spare, inp (lk links i ++ List.ofFn v ++ task.name (base κ g)), b) ∧
      d (.nonce b) = s (.nonce, inp (lk links i ++ List.ofFn v ++ task.name (base κ g)), b) ∧
      d (.batch b) = s (.batch, inp (lk links i ++ List.ofFn v ++ task.name (base κ g)), b)) ∧
      (∀ b, d (.hedgeSeed b) = s (.hedgeSeed, inp (lk links i ++ List.ofFn v ++ task.name (base κ g)), b)) ∧
      (∀ b, d (.hedge b) = s (.hedge, inp (List.ofFn (hsd d) ++ word 0 ++ word 0), b)) ∧
      ∀ y, d (.sign y) = s (.sign, inp (ck κ g ids i ++ List.ofFn (hdg d) ++ List.ofFn y), false) := by
    simp only [← hd, hsd, hdg, taken, place, hc', Option.bind_some, if_pos hi', Option.elim, hs, ht, and_self, implies_true]
  have e1 : (realS κ g s).hedgeSeed (lk links i) (List.ofFn v) (task.name (base κ g)) = List.ofFn (hsd d) := by
    show List.ofFn ((merge g s).at .hedgeSeed _) = _; rw [at_eq _ _ bl, hsd, dv.2.1, dv.2.1]; rfl
  have e2 : (realS κ g s).hedge (List.ofFn (hsd d)) 0 = List.ofFn (hdg d) := by
    show List.ofFn ((merge g s).at .hedge (_ ++ word 0 ++ word 0)) = _; rw [at_eq _ _ (by simp [word_len]), hdg, dv.2.2.1, dv.2.2.1]; rfl
  have e3 : (realS κ g s).batchSeed (lk links i) (List.ofFn v) (task.name (base κ g)) = List.ofFn (glue (d (.batch false)) (d (.batch true))) := by
    show List.ofFn ((merge g s).at .batchSeed _) = _; rw [at_eq _ _ bl, (dv.1 _).2.2, (dv.1 _).2.2]; rfl
  rw [drawn_put, join_ers (S := realS κ g s) (a := identity p κ ids i []) (a' := mine κ ids i) (link := lk links i) (v := List.ofFn v) held rfl
    (by show List.ofFn _ = List.ofFn ((merge g s).at .nonce _); rw [at_eq _ _ bl, (dv.1 _).2.1, (dv.1 _).2.1]; rfl)
    (by show List.ofFn _ = List.ofFn ((merge g s).at .spareSeed _); rw [at_eq _ _ bl, (dv.1 _).1, (dv.1 _).1]; rfl)
    (kem_of hi.1 T.kem) rfl rfl (by rw [e1, e2]; exact signs_of (by simp) dv.2.2.2) (digest_len κ g)]
  have hj : (Mach κ g s H E Ends wide).join (identity p κ ids i []) c job i (lk links i) held (List.ofFn v) =
    join (put (base κ g) (realS κ g s)) (identity p κ ids i []) task i (lk links i) held (List.ofFn v) := ht ▸ rfl
  rw [hj]
  cases hy : join (put (base κ g) (realS κ g s)) (identity p κ ids i []) task i (lk links i) held (List.ofFn v) with
  | none => dsimp only [Option.map]; rw [ghost_same rfl]; exact ⟨rfl, T⟩
  | some y =>
    dsimp only [Option.map]; unfold ghost; rw [if_pos (by simp)]
    refine ⟨rfl, T.linked, hc.symm, T.approved, T.disk, T.kem, T.coins, by simpa using T.len, fun m x hm => ?_, T.stores⟩
    by_cases lt : m < r.procs.length
    · rw [List.getElem?_append_left lt] at hm; obtain ⟨c, a, y, b, t⟩ := T.procs m x hm
      exact ⟨c, a, y, by rw [Option.mem_def, List.getElem?_append_left (T.len.1 ▸ lt)]; exact b,
        by rw [List.getD_append _ _ _ _ (T.len.2 ▸ lt)]; exact t⟩
    · obtain rfl : m = r.procs.length := by have := (List.getElem?_eq_some_iff.1 hm).1; simp at this; omega
      obtain rfl := Option.some.inj (List.getElem?_concat_length.symm.trans hm)
      refine ⟨c, hc, _, by rw [← T.len.1]; exact List.getElem?_concat_length, ?_⟩
      rw [← T.len.2, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      unfold join at hy; dsimp only at hy; obtain ⟨-, hy⟩ := Option.ite_none_right_eq_some.1 hy; cases hy
      have tk : task.kind ≠ .reshare ∧ task.who = c := by subst ht; cases job <;> exact ⟨by simp [Job.task], rfl⟩
      exact ⟨rfl, rfl, rfl, hi.1, rfl, rfl, ⟨tk.1, fun h => absurd rfl (h _)⟩, tk.2, ⟨by dsimp only; exact e1, by simp only [List.getD_cons_zero, List.length_ofFn]⟩,
        fun b h => by cases h; exact ⟨e3, List.length_ofFn⟩, fun h => absurd rfl (h _)⟩
theorem link_ers {O : Oracles} {S S' : Keyed} {a a' : Identity} {link pu} (h : S'.linkKemSeed [] = S.linkKemSeed link) (h' : Signs O S S' a a')
    (len : ∀ k b, (O.digest k b).length = 64) : linkRecord (put O S) a link pu = linkRecord (put O S') a' [] pu := by
  unfold linkRecord; dsimp only; rw [h, h' _ _ (len ..)]
theorem coupled_seed {α β : Type} {Rel : α → β → Prop} {f : Seed → α} {f' : Seed × Draw p → β} (h : ∀ v e, Rel (f v) (f' (v, e))) :
    Coupled Rel 1 0 (Env.closed.law (f <$> sample (unif Seed))) ((unif (Seed × Draw p)).map f') := fun F F' _ hF => by
  rw [Env.law_map, Env.law_sample, mean_map, mean_map, mean_unif_prod, one_mul, add_zero]
  exact mean_mono _ fun v _ => le_mean _ fun e _ => hF _ _ (h v e)
theorem coupled_pure {α β : Type} {Rel : α → β → Prop} {a : α} {f' : Seed × Draw p → β} (h : ∀ v e, Rel a (f' (v, e))) :
    Coupled Rel 1 0 (Env.closed.law (pure a)) ((unif (Seed × Draw p)).map f') := fun F F' _ hF => by
  rw [Env.law_pure, mean_pure, mean_map, one_mul, add_zero]; exact le_mean _ fun w _ => hF _ _ (h w.1 w.2)
theorem step_tie (T : Tie κ g s H E Ends wide links r u) (x : Move) :
    Coupled (fun a b => a.1 = b.1 ∧ Tie κ g s H E Ends wide links a.2 b.2) 1 0
      (Env.closed.law (Party.answer p κ (merge g s) (Mach κ g s H E Ends wide) ids links x r)) (left κ g H E Ends wide ids links s x u) := by
  cases x with
  | hash x => rw [Party.answer, Env.law_pure]; exact Coupled.pure ⟨rfl, T⟩
  | link i pu =>
    simp only [Party.answer, ← T.linked]; split <;> rename_i c
    · refine coupled_seed fun v e => ?_
      simp only [apply, if_pos c]; rw [ghost_same (by rfl)]
      refine ⟨congrArg pure ?_, congrArg _ rfl, T.record, T.approved, T.disk, T.kem, T.coins, T.len, T.procs, T.stores⟩
      rw [real_put, drawn_put]
      exact link_ers (kem_of c.1 T.kem) (signs_of (by simp) fun y => by simp only [taken, place, if_pos (And.intro c.1 c.2.1), Option.elim]) (digest_len κ g)
    · exact coupled_pure fun v e => T.same (by simp only [apply, if_neg c])
  | record c =>
    simp only [Party.answer, ← T.linked, ← T.record]; split <;> rename_i h
    · refine coupled_pure fun v e => ?_
      have h' : Records κ ids u.1 c := h
      simp only [apply, if_pos h']; rw [ghost_same (by rfl)]
      refine ⟨trivial, rfl, rfl, T.approved, T.disk, T.kem, fun c' hc => ?_, T.len, fun n x hx => ?_, T.stores⟩
      · cases hc; exact ⟨h.2.1, fun i l f => by simp only [taken, place, h', f, and_self, if_true, Option.elim]⟩
      · obtain ⟨c, hc, -⟩ := T.procs n x hx; rw [← T.record, h.1] at hc; cases hc
    · exact coupled_pure fun v e => T.same (by simp only [apply]; exact if_neg h)
  | join i job =>
    simp only [Party.answer]
    cases hc : r.record with
    | none => exact coupled_pure fun v e => T.same (by simp only [apply, T.record, hc, Option.elim])
    | some c =>
      dsimp only; split <;> rename_i h
      · exact coupled_seed fun v e => hc ▸ join_tie (job := job) (ids := ids) T v e hc h
      · exact coupled_pure fun v e => T.same (by simp only [apply, T.record, hc, Option.elim, T.len.1, if_neg h])
  | deliver n b =>
    refine coupled_pure fun v e => ?_
    split <;> rename_i hb
    · exact T.same (by simp only [apply, if_pos hb])
    cases hx : r.procs[n]? with
    | none => exact T.same (by simp only [apply, if_neg hb, List.getElem?_eq_none (T.len.1 ▸ List.getElem?_eq_none_iff.1 hx), Option.elim])
    | some x => exact deliver_tie T n b v e hb hx
  | approve n ctx m =>
    refine coupled_pure fun v e => ?_
    split <;> rename_i hb
    · exact T.same (by simp only [apply, if_pos hb])
    cases hx : r.procs[n]? with
    | none => exact T.same (by simp only [apply, if_neg hb, List.getElem?_eq_none (T.len.1 ▸ List.getElem?_eq_none_iff.1 hx)])
    | some x =>
      obtain ⟨c, hc, y, hy, t⟩ := T.procs n x hx
      obtain ⟨i, job, x⟩ := x; obtain ⟨i', job', x', w⟩ := y
      obtain ⟨rfl, rfl, rfl⟩ : i' = i ∧ job' = job ∧ x' = ers x := ⟨t.party, t.job, t.member⟩
      have hy' : u.1.procs[n]? = some _ := hy
      cases job' with
      | keygen => exact T.same (by simp only [apply, if_neg hb, hy'])
      | sign name B a =>
        dsimp only
        cases hs : r.stored i' name with
        | none => exact T.same (by simp only [apply, if_neg hb, hy', T.stored, hs, Option.map, Option.elim])
        | some h =>
          simp only [apply, if_neg hb, hy', T.stored, hs, Option.map, Option.elim]; rw [ghost_same (by simp)]
          refine ⟨trivial, T.linked, T.record, by rw [T.approved]; rfl, T.disk, T.kem, T.coins, by simpa using T.len, fun k y hk => ?_, T.stores⟩
          have lt := (List.getElem?_eq_some_iff.1 hx).1
          by_cases c' : n = k
          · subst c'; rw [List.getElem?_set_self lt] at hk; cases hk
            exact ⟨c, hc, _, List.getElem?_set_self (T.len.1 ▸ lt), { t with
              member := rfl, fit := ⟨t.fit.kind, fun h => ⟨{ (t.fit.dealt h).1 with }, (t.fit.dealt h).2⟩⟩ }⟩
          · rw [List.getElem?_set_ne c'] at hk; simp only [Option.mem_def, List.getElem?_set_ne c']; exact T.procs k y hk
  | endorse i name m =>
    simp only [Party.answer]; split <;> rename_i hb
    · exact coupled_pure fun v e => T.same (by simp only [apply, if_pos hb])
    cases hs : r.stored i name with
    | none => exact coupled_pure fun v e => T.same (by simp only [apply, if_neg hb, T.stored, hs, Option.map, Option.elim])
    | some h =>
      refine coupled_seed fun v e => ?_
      simp only [apply, if_neg hb, T.stored, hs, Option.map_some, Option.elim]; rw [ghost_same (by rfl)]
      refine ⟨congrArg pure ?_, T.linked, T.record, by rw [T.approved]; rfl, T.disk, T.kem, T.coins, T.len, T.procs, T.stores⟩
      rw [real_put, drawn_put, T.record]
      exact (signs_of (by simp) (fun y => by simp only [taken, place, T.stored, hs, Option.map, Option.isSome_some, if_true, Option.elim]) _ _ (digest_len κ g ..)).symm
theorem Tie.won (T : Tie κ g s H E Ends wide links r u) {NG N y} (h : Wins (p := p) H E NG N y r) : Won H E NG N y u.1 := by
  obtain ⟨d, hd, h1, h2, h3, h4⟩ := h
  have o : u.1.opens = r.opened := by
    unfold Drawn.State.opens Party.State.opened; congr 1
    rw [List.flatMap_def, List.flatMap_def]; congr 1
    refine List.ext_getElem? fun n => ?_
    simp only [List.getElem?_map]
    cases hx : r.procs[n]? with
    | none => rw [List.getElem?_eq_none (T.len.1 ▸ List.getElem?_eq_none_iff.1 hx)]; rfl
    | some x => obtain ⟨c, -, y, hy, t⟩ := T.procs n x hx; rw [hy]; simp only [Option.map_some, t.member, t.job]; rfl
  refine ⟨unlink d, ?_, h1, T.approved ▸ h2, by unfold Drawn.State.born; rw [o]; exact h3, o ▸ h4⟩
  rw [T.disk]; exact (List.find?_map (f := unlink) ..).trans (congrArg (Option.map unlink) hd)
theorem exact : Exact := fun p κ H E Ends wide NG N 𝒜 _ _ g _ _ _ ids links s => by
  have free {α : Type} (P : Prog Move Move.Reply α) : P.Spent (fun _ => 0) 0 := by induction P <;> simp_all [Prog.Spent]
  have := Coupled.run (c := fun _ => 0) (κ := 1) (δ := 0) (Inv := fun _ => Tie κ g s H E Ends wide links) le_rfl
    (fun x r u _ _ T => by simpa using step_tie (ids := ids) T x) (free (𝒜 (keysOf κ ids)))
    (show Tie κ g s H E Ends wide links ⟨[], none, [], [], []⟩ (blank fun i => whole s .kem (inp (List.ofFn (links i))), []) from
      ⟨rfl, rfl, rfl, rfl, rfl, by simp, ⟨rfl, rfl⟩, by simp, by simp⟩)
  simpa using this _ _ (fun _ => ind_le_one _) fun a b h => ind_mono fun w => h.1 ▸ h.2.elim fun _ t => t.won w
end Gyre.Party.Seeds
