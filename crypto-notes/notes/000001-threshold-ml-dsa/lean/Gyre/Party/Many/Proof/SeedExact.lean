import Gyre.Party.Many.Proof.SeedTie
import Gyre.Party.Many.Proof.Gifted
/-! # Exact: on a whole table, the code's game is the left game -/
noncomputable section
namespace Gyre.Party.Many.Seeds
open Common Classical Finset Member Gyre.Party.Seeds
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet)
variable {p : Setup} (κ : Fixed) {K : ℕ} (g : Table) (s : Pt → Seed32) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (dec : Decoder) (wide : Bool)
  (ids : Fin p.N → Seed) (links : Fin K → Seed)

abbrev Mach := machine (Party.oracles κ (merge g s)) H E Ends dec
abbrev Real (p : Setup) := State p Member Share
abbrev bare (h : Share) : Share := { h with link := [] }
def unlink (x : Entry p Share) : Entry p Share := { x with held := bare x.held }
/-- The state with shares that hold no link seed, and with the processes `P`. -/
def shade (r : Real p) (P : List (Pr p)) : Drawn.State p := ⟨r.seeds, P, r.disk.map unlink, r.gone, r.approved, r.leaving⟩
structure ProcTie (x : Proc p Member) (y : Pr p) (a : Bytes × Bytes) : Prop where
  (eq : y = ⟨x.party, x.slot, x.record, x.job, ers x.member, y.member.2⟩) (link : x.member.link = lk links x.slot) (lt : x.slot < K) (fit : Fit x.member)
  (who : x.member.task.who = x.record) (nodup : x.record.keys.Nodup) (small : x.record.keys.length ≤ p.T)
  (hedge : x.member.hedge = a.2 ∧ a.2.length = 64) (waits : ∀ b, x.member.phase = .hello b → b = a.1 ∧ b.length = 64)
  (dealt : (∀ b, x.member.phase ≠ .hello b) → x.member.seed = List.ofFn y.member.2.seed ∧
    Dealt κ s ids x.record y.member.2 (x.member.seed ++ (x.member.batch.sid ++ word x.member.me)))
structure Tie (r : Real p) (u : Drawn.State p × Ghost) : Prop where
  (eq : u.1 = shade r u.1.procs) (cap : r.seeds.length ≤ K) (len : u.1.procs.length = r.procs.length ∧ u.2.length = r.procs.length)
  (procs : ∀ (n : ℕ) x, r.procs[n]? = some x → ∃ y, u.1.procs[n]? = some y ∧ ProcTie κ s ids links x y (u.2.getD n ([], [])))
theorem Tie.start : Tie κ s ids links blank (blank, []) := ⟨rfl, Nat.zero_le _, ⟨rfl, rfl⟩, by simp [blank]⟩
variable {κ g s H E Ends dec wide ids links} {r : Real p} {P : List (Pr p)} {gh : Ghost}
theorem shade_held (a) : (shade r P).held a = (r.held a).map unlink := by
  simp only [State.held, shade, List.zipIdx_map, List.find?_map, Option.map_map]; rfl
theorem shade_stored (j name) : (shade r P).stored (·.sharing) j name = (r.stored (·.sharing) j name).map (Prod.map unlink id) := by
  simp only [State.stored, shade, List.zipIdx_map, List.find?_map]; rfl
theorem shade_had (j name) : (shade r P).had (·.sharing) j name = r.had (·.sharing) j name := by
  simp only [State.had, shade, List.mem_map, exists_exists_and_eq_and]; rfl
theorem held_held (o : Option (Entry p Share)) : (o.map unlink).map (·.held) = (o.map (·.held)).map bare := by cases o <;> rfl
theorem slot_lt {σ Held : Type} {s : State p σ Held} {j u a} (h : s.slot j u = some a) : a < s.seeds.length :=
  (List.findIdx?_eq_some_iff_getElem.1 h).1
abbrev Next (x : Move p) (u : Drawn.State p × Ghost) (v : Seed) (e : Draw p) (a : Except Abort Bytes × Real p) : Prop :=
  let d := taken κ K g wide ids links s x u.1 u.2 v e; let y := apply κ K g H E Ends dec wide ids (vaultOf links s) x u.1 d
  a.1 = y.1 ∧ Tie κ s ids links a.2 (y.2, ghost u.1 y.2 u.2 d)
theorem ghost_same {a b : Drawn.State p} {gh d} (h : b.procs.length = a.procs.length) : ghost a b gh d = gh := if_neg (by omega)
theorem ghost_grow {a b : Drawn.State p} {gh d} (h : a.procs.length < b.procs.length) : ghost a b gh d = gh ++ [(bs d, List.ofFn (hsd d))] := if_pos h
theorem Tie.set (T : Tie κ s ids links r (shade r P, gh)) {n x x' y'} (hx : r.procs[n]? = some x) (t : ProcTie κ s ids links x' y' (gh.getD n ([], [])))
    (m : ℕ) (z) (hm : (r.procs.set n x')[m]? = some z) : ∃ y, (P.set n y')[m]? = some y ∧ ProcTie κ s ids links z y (gh.getD m ([], [])) := by
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  by_cases c : n = m
  · subst c; rw [List.getElem?_set_self lt] at hm; cases hm; exact ⟨_, List.getElem?_set_self (T.len.1.symm ▸ lt :), t⟩
  · rw [List.getElem?_set_ne c] at hm ⊢; exact T.procs m z hm
theorem deliver_tie (hC : p.T ≤ #p.C) (T : Tie κ s ids links r (shade r P, gh)) (n b v e) {x} (hb : ¬ Shut r b) (hx : r.procs[n]? = some x) :
    let y := x.member.step (Party.oracles κ (merge g s)) H E Ends (some (identity κ ids x.party [])) b
    let z := y.2.takeShare ((r.held x.slot).map (·.held))
    let new := (y.2.takeShare none).1.toList; let kept := z.1.filter fun h => ¬ r.had (·.sharing) x.party h.1.sharing.name
    Next (κ := κ) (g := g) (s := s) (H := H) (E := E) (Ends := Ends) (dec := dec) (wide := wide) (ids := ids) (links := links) (.deliver n b) (shade r P, gh) v e
      (kept.elim y.1 (pure ·.2), { r with
        procs := r.procs.set n { x with member := z.2 }
        disk := r.disk ++ new.map fun h => ⟨x.party, x.slot, h.1, x.record, h.1.sharing.name, Many.Fit κ ids x.record⟩
        gone := if kept.isSome then r.gone else new.map (fun _ => r.disk.length) ++ r.gone }) := by
  obtain ⟨y, hy, t⟩ := T.procs n x hx
  obtain ⟨j, a, c, job, x⟩ := x; obtain ⟨j', a', c', job', x', w⟩ := y
  cases t.eq
  have hy' : (shade r P).procs[n]? = some _ := hy
  have hb' : ¬ Shut (shade r P) b := hb
  unfold Next; dsimp only
  generalize hd : taken κ K g wide ids links s (.deliver n b) (shade r P) gh v e = d
  have dh : List.ofFn (hdg d) = (realS κ g s).hedge x.hedge ((x.calls + 1) % 2 ^ 64) := by
    show _ = List.ofFn ((merge g s).at .hedge _)
    rw [at_eq _ _ (by have := t.hedge; dsimp only at this; simp only [List.length_append, word_len, this.1, this.2]; norm_num), t.hedge.1, ← hd]
    simp only [hdg, taken, place, if_neg hb', hy', Option.bind_some, Option.elim]; rfl
  have ds (y) : d (.sign y) = s (.sign, inp (ck κ g ids j ++ List.ofFn (hdg d) ++ List.ofFn y), false) := by
    simp only [← hd, hdg, taken, place, if_neg hb', hy', Option.bind_some, Option.elim]
  have dk : ∀ bs, x.phase = .hello bs → ∀ B ∈ opens (base κ g) x b, List.ofFn (d .session) = (realS κ g s).sessionSeed bs B.sid x.me ∧
      Dealt κ s ids c { w with keys := fun l => d (.key l), coins := fun l => d (.coin l), seed := d .session }
        (List.ofFn (d .session) ++ (B.sid ++ word x.me)) ∧ B.sid.length = 64 := fun bs hp B hB => by
    have hl : B.sid.length = 64 := (opens_some (digest_len κ g) hB).2
    have hB' : opens (base κ g) (ers x) b = some B := (opens_ers ..).trans hB
    refine ⟨?_, fun i l hi => ?_, hl⟩
    · show _ = List.take 32 (List.ofFn ((merge g s).at .sessionSeed (bs ++ B.sid ++ word x.me)))
      rw [at_eq _ _ (by simp [word_len, hl, (t.waits bs hp).2]), List.append_assoc, (t.waits bs hp).1, ← hd]
      simp only [taken, place, if_neg hb', hy', Option.bind_some, Option.elim, hB', Option.map_some]; exact (half_glue ..).symm
    · simp only [← hd, taken, place, if_neg hb', hy', Option.bind_some, Option.elim, hB', Option.map_some, numberOf_of t.nodup hi]; exact ⟨rfl, rfl⟩
  let w' : Wallet p := if Waits (ers x) then { w with keys := fun l => d (.key l), coins := fun l => d (.coin l), seed := d .session } else w
  have who : x.task.who = c := t.who
  have key := step_rel (O := base κ g) (S := realS κ g s) (S' := drawnS κ K g ids (vaultOf links s) c a w' fun y => d (.sign y)) (H := H) (E := E)
    (Ends := Ends) (id := identity κ ids j []) (id' := mine κ ids j) t.fit
    ⟨digest_len κ g, signs_of (by rw [← dh]; simp) (dh ▸ ds), t.link ▸ kem_of t.lt, t.link ▸ links_of t.lt, rfl⟩ b (fun hp => by
      have : ¬ Waits (ers x) := fun h => let ⟨b, h⟩ := waits_ers.1 h; hp b h
      rw [who]; simp only [w', if_neg this]
      exact keys_of hC t.small (by rw [(t.dealt hp).1]; simp) (t.fit.dealt hp).2.2 (t.dealt hp).2) fun bs hp B hB => by
      obtain ⟨a1, a2, a3⟩ := dk bs hp B hB
      rw [who, ← a1]; simp only [w', if_pos (waits_ers.2 ⟨bs, hp⟩)]; exact keys_of hC t.small (by simp) a3 a2
  rw [real_put]
  simp only [apply, if_neg hb', hy', Option.elim, shade_held, held_held, shade_had]
  rw [drawn_put]
  generalize x.step (put _ _) H E Ends _ b = A at key ⊢
  generalize (ers x).step (put _ _) H E Ends _ b = A' at key ⊢
  obtain ⟨l, z⟩ := A; obtain ⟨l', z'⟩ := A'
  obtain ⟨rfl, ⟨e1, e2⟩, f1, f2, -, f3, f4, f5, -, f6⟩ := key
  dsimp only at *
  have seed : (∀ b, z.phase ≠ .hello b) → z.seed = List.ofFn w'.seed ∧ Dealt κ s ids c w' (z.seed ++ (z.batch.sid ++ word z.me)) := fun hz => by
    rw [f4]; revert f6; split
    · rename_i bs B hp hB; rintro ⟨-, rfl, e⟩; obtain ⟨a1, a2, -⟩ := dk bs hp _ hB
      simp only [w', if_pos (waits_ers.2 ⟨bs, hp⟩), e, ← a1]; exact ⟨trivial, a2⟩
    · rename_i bs hp _; exact fun h => absurd (h.1.trans hp) (hz _)
    · rename_i h1 h2; rintro ⟨-, e, e'⟩
      have hp : ∀ b, x.phase ≠ .hello b := fun b' hp => by cases o : opens (base κ g) x b; exact h2 _ hp o; exact h1 _ _ hp o
      simp only [w', if_neg fun h => let ⟨b, h⟩ := waits_ers.1 h; hp b h, e, e']; exact t.dealt hp
  rw [ghost_same (by simp), take_ers, show (ers z).takeShare none = _ from take_ers z none]
  have tz (held) : (z.takeShare held).2 = { z with stored := none } := rfl
  simp only [tz, Option.filter_map, Function.comp_def, Option.isSome_map]
  generalize (z.takeShare none).1 = o'
  generalize Option.filter _ (z.takeShare _).1 = o
  refine ⟨?_, ?_, T.cap, by simpa using T.len, T.set hx ⟨rfl, f5.trans t.link, t.lt, ⟨fun h => ⟨{ (f1.dealt h).1 with }, (f1.dealt h).2⟩⟩, f3 ▸ who,
    t.nodup, t.small, f2 ▸ t.hedge, fun b' hp => ?_, seed⟩⟩
  · have : l = patch (List.ofFn w'.seed) l' := by
      rw [e1]; unfold patch; split; rw [(seed fun b h => by obtain ⟨r, h', -⟩ := e2 ‹_›; simp [h] at h').1]; rfl
    subst this; cases o <;> rfl
  · cases o' <;> simp [shade, unlink]
  · revert f6; split
    · exact fun h => absurd hp (h.1 _)
    · exact fun h => t.waits b' (h.1.symm.trans hp)
    · exact fun h => absurd hp (h.1 _)
theorem Tie.same {u} (T : Tie κ s ids links r u) {x v e a} (h : apply κ K g H E Ends dec wide ids (vaultOf links s) x u.1 (taken κ K g wide ids links s x u.1 u.2 v e) = (a, u.1)) :
    Next (g := g) (H := H) (E := E) (Ends := Ends) (dec := dec) (wide := wide) (κ := κ) (s := s) (ids := ids) (links := links) x u v e (a, r) := by
  unfold Next; dsimp only; rw [h, ghost_same rfl]; exact ⟨rfl, T⟩
theorem join_some {O me task i link held v y} (h : join O me task i link held v = some y) : task.who.keys.Nodup ∧ task.who.keys.length ≤ 128 ∧
    i ∈ task.who.all ∧ y.1.task = task ∧ y.1.me = i ∧ y.1.link = link ∧ y.1.calls = 0 ∧ y.1.hedge = O.hedgeSeed link v (task.name O) ∧
    y.1.phase = .hello (O.batchSeed link v (task.name O)) := by
  unfold join at h; dsimp only at h; obtain ⟨c, h⟩ := Option.ite_none_right_eq_some.1 h; cases h
  exact ⟨c.1.1.2.2.2.2.2.1, c.1.1.2.2.2.1, c.2.1, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem task_who (job : Job) (c wide o) : (job.task c wide o).who = c := by cases job <;> rfl
theorem join_tie (T : Tie κ s ids links r (shade r P, gh)) {j a} {c : Committee} {job : Job} (v e) (ha : r.slot j (c.purpose (base κ g)) = some a) :
    let O := Party.oracles κ (merge g s); let held := r.held a; let task := job.task c wide (held.map (·.held.sharing))
    let leaving := if ∃ h ∈ held, ∃ d ∈ task.target, h.fit ∧ ¬ Many.Fit κ ids d then held.toList.map (r.procs.length, ·.root) ++ r.leaving else r.leaving
    r.procs.length < p.procs ∧ Formed p c ∧ (∀ d ∈ task.target, Formed p d) ∧ job.name = held.map (·.held.sharing.name) →
    Next (κ := κ) (g := g) (s := s) (H := H) (E := E) (Ends := Ends) (dec := dec) (wide := wide) (ids := ids) (links := links) (.join j c job) (shade r P, gh) v e
      ((join O (identity κ ids j []) task (Many.place κ ids j c) (lk links a) (held.map (·.held)) (List.ofFn v)).elim (throw .outOfTurn, r) fun y =>
        (pure y.2, { r with
          procs := r.procs ++ [⟨j, a, c, job, y.1⟩], leaving })) := by
  intro O held task leaving hi
  have lt : a < K := (slot_lt ha).trans_le T.cap
  have ha' : (shade r P).slot j (c.purpose (base κ g)) = some a := ha
  have ht : taskOf wide (shade r P) a c job = task := by rw [taskOf, shade_held, Option.map_map]; rfl
  have ln : (shade r P).procs.length = r.procs.length := T.len.1
  unfold Next; dsimp only; generalize hd : taken κ K g wide ids links s (.join j c job) (shade r P) gh v e = d
  simp only [apply, ha', Option.elim, ht, ln, shade_held, held_held]
  rw [if_pos (by rw [Option.map_map]; exact hi)]
  have bl : (lk links a ++ List.ofFn v ++ task.name (base κ g)).length < 2 ^ 64 := by simp [lk_len, Task.name, digest_len]
  have dv : (∀ b, d (.spare b) = s (.spare, inp (lk links a ++ List.ofFn v ++ task.name (base κ g)), b) ∧
      d (.nonce b) = s (.nonce, inp (lk links a ++ List.ofFn v ++ task.name (base κ g)), b) ∧
      d (.batch b) = s (.batch, inp (lk links a ++ List.ofFn v ++ task.name (base κ g)), b)) ∧
      (∀ b, d (.hedgeSeed b) = s (.hedgeSeed, inp (lk links a ++ List.ofFn v ++ task.name (base κ g)), b)) ∧
      (∀ b, d (.hedge b) = s (.hedge, inp (List.ofFn (hsd d) ++ word 0 ++ word 0), b)) ∧
      ∀ y, d (.sign y) = s (.sign, inp (ck κ g ids j ++ List.ofFn (hdg d) ++ List.ofFn y), false) := by
    simp only [← hd, hsd, hdg, taken, place, ha', Option.bind_some, if_pos lt, Option.elim, ht, and_self, implies_true]
  have e1 : (realS κ g s).hedgeSeed (lk links a) (List.ofFn v) (task.name (base κ g)) = List.ofFn (hsd d) := by
    show List.ofFn ((merge g s).at .hedgeSeed _) = _; rw [at_eq _ _ bl, hsd, dv.2.1, dv.2.1]; rfl
  have e2 : (realS κ g s).hedge (List.ofFn (hsd d)) 0 = List.ofFn (hdg d) := by
    show List.ofFn ((merge g s).at .hedge (_ ++ word 0 ++ word 0)) = _; rw [at_eq _ _ (by simp [word_len]), hdg, dv.2.2.1, dv.2.2.1]; rfl
  have e3 : (realS κ g s).batchSeed (lk links a) (List.ofFn v) (task.name (base κ g)) = bs d := by
    show List.ofFn ((merge g s).at .batchSeed _) = _; rw [at_eq _ _ bl, bs, (dv.1 _).2.2, (dv.1 _).2.2]; rfl
  rw [drawn_put, join_ers (S := realS κ g s) (a := identity κ ids j []) (a' := mine κ ids j) (link := lk links a) (v := List.ofFn v) (held.map (·.held)) rfl
    (by show List.ofFn _ = List.ofFn ((merge g s).at .nonce _); rw [at_eq _ _ bl, (dv.1 _).2.1, (dv.1 _).2.1]; rfl)
    (by show List.ofFn _ = List.ofFn ((merge g s).at .spareSeed _); rw [at_eq _ _ bl, (dv.1 _).1, (dv.1 _).1]; rfl)
    (kem_of lt) rfl rfl (by rw [e1, e2]; exact signs_of (by simp) dv.2.2.2) (digest_len κ g), ← real_put]
  cases hy : join O (identity κ ids j []) task (Many.place κ ids j c) (lk links a) (held.map (·.held)) (List.ofFn v) with
  | none => dsimp only [Option.map]; rw [ghost_same rfl]; exact ⟨rfl, T⟩
  | some y =>
    simp only [Option.map_some]; rw [ghost_grow (by simp)]
    refine ⟨trivial, ?_, T.cap, by simpa using T.len, fun m x hm => ?_⟩
    · simp only [shade, held, leaving]; cases r.held a <;> simp [unlink]
    by_cases lt' : m < r.procs.length
    · rw [List.getElem?_append_left lt'] at hm; obtain ⟨y, b, t⟩ := T.procs m x hm
      exact ⟨y, by rw [List.getElem?_append_left (ln ▸ lt')]; exact b, by rw [List.getD_append _ _ _ _ (T.len.2 ▸ lt')]; exact t⟩
    · obtain rfl : m = r.procs.length := by have := (List.getElem?_eq_some_iff.1 hm).1; simp at this; omega
      obtain rfl := Option.some.inj (List.getElem?_concat_length.symm.trans hm)
      refine ⟨_, by rw [← ln]; exact List.getElem?_concat_length, ?_⟩
      rw [← T.len.2, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      obtain ⟨b1, b2, -, b3, -, b4, -, b5, b6⟩ := join_some hy
      rw [task_who] at b1 b2
      exact ⟨rfl, b4, lt, ⟨fun h => absurd b6 (h _)⟩, by rw [b3, task_who], b1, hi.2.1.2.2.2.2.2.2.2.1, ⟨b5.trans e1, List.length_ofFn⟩,
        fun b h => by cases b6.symm.trans h; exact ⟨e3, List.length_ofFn⟩, fun h => absurd b6 (h _)⟩
section
variable {O : Oracles} {S S' : Keyed} {a a' : Identity} {x : Task} {i : ℕ} {link : Bytes} (h0 : a'.vk = a.vk) (h : S'.linkKemSeed [] = S.linkKemSeed link)
include h0 h
theorem gifts_ers (held : Option Share) (b) : gifts (put O S') a' x i [] (held.map bare) b = gifts (put O S) a x i link held b := by
  have u (n k b l) : unwrap (put O S') x n i [] k b l = unwrap (put O S) x n i link k b l := by
    unfold unwrap; rw [show (put O S').linkKemSeed [] = (put O S).linkKemSeed link from h]; rfl
  unfold gifts; simp only [u]
  cases x.target; rfl
  cases x.sharing; rfl
  exact if_congr (by rw [h0, Option.map_eq_none_iff, h]; rfl) rfl rfl
theorem receive_ers (h' : Signs O S S' a a') (len : ∀ k b, (O.digest k b).length = 64) (held : Option Share) (b) :
    receive (put O S') dec a' x i [] (held.map bare) b = (receive (put O S) dec a x i link held b).map fun y => (bare y.1, y.2) := by
  unfold receive; rw [gifts_ers h0 h]
  cases gifts (put O S) a x i link held b with
  | error => rfl
  | ok l =>
    dsimp only [bind, Except.bind]; split
    · rw [h' _ _ (len ..), show made (put O S') = made (put O S) from rfl, show Committee.name (put O S') = Committee.name (put O S) from rfl]
      generalize through _ _ _ _ = t; rfl
    · rfl
end
theorem step_tie (hC : p.T ≤ #p.C) {u} (T : Tie κ s ids links r u) (x : Move p) :
    Coupled (fun a b => a.1 = b.1 ∧ Tie κ s ids links a.2 b.2) 1 0
      (Env.closed.law (answer κ K ids (merge g s) (Mach κ g s H E Ends dec) links wide x r)) (left κ K g H E Ends dec wide ids links s x u) := by
  obtain ⟨t, gh⟩ := u
  obtain ⟨P, rfl⟩ : ∃ P, t = shade r P := ⟨_, T.eq⟩
  have ln : (shade r P).procs.length = r.procs.length := T.len.1
  have none' {n : ℕ} (h : r.procs[n]? = none) : (shade r P).procs[n]? = none := List.getElem?_eq_none (ln ▸ List.getElem?_eq_none_iff.1 h)
  have sg {j c a v w} {d : Draw p} (h : ∀ y, d (.sign y) = s (.sign, inp (ck κ g ids j ++ List.ofFn v ++ List.ofFn y), false)) :=
    signs_of (κ := κ) (g := g) (s := s) (ids := ids) (c := c) (j := j) (a := a) (v := vaultOf links s) (w := w) (List.length_ofFn (f := (v : Seed))) h
  cases x with
  | hash x => simp only [Many.answer, Env.law_pure]; exact Coupled.pure ⟨rfl, T⟩
  | link j c old =>
    simp only [Many.answer]; split <;> rename_i h
    · refine coupled_seed fun v e => ?_
      simp only [apply]; rw [if_pos (by exact h), ghost_same (by rfl)]
      refine ⟨congrArg pure ?_, rfl, by simpa using h.2.2.2.2.2.2, T.len, T.procs⟩
      rw [real_put, drawn_put]
      exact link_ers (kem_of h.2.2.2.2.2.2) (sg fun y => by simp only [taken, place, Option.elim]) (digest_len κ g)
    · exact coupled_pure fun v e => T.same (by simp only [apply]; exact if_neg h)
  | join j c job =>
    simp only [Many.answer]
    cases ha : r.slot j (c.purpose (base κ g)) with
    | none => erw [ha]; exact coupled_pure fun v e => T.same (by simp only [apply]; erw [ha]; rfl)
    | some a =>
      erw [ha]; dsimp only [Option.elim]; split <;> rename_i h
      · exact coupled_seed fun v e => join_tie T v e ha h
      · refine coupled_pure fun v e => T.same ?_
        simp only [apply]; erw [ha]; simp only [Option.elim, taskOf, shade_held, Option.map_map, ln]; exact if_neg h
  | deliver n b =>
    refine coupled_pure fun v e => ?_
    split <;> rename_i hb
    · exact T.same (by simp only [apply]; exact if_pos hb)
    cases hx : r.procs[n]? with
    | none => erw [hx]; exact T.same (by simp only [apply, none' hx, Option.elim, ite_self])
    | some x => erw [hx]; exact deliver_tie hC T n b v e hb hx
  | approve n ctx m =>
    refine coupled_pure fun v e => ?_
    split <;> rename_i hb
    · exact T.same (by simp only [apply, if_pos hb])
    cases hx : r.procs[n]? with
    | none => erw [hx]; exact T.same (by simp only [apply, if_neg hb, none' hx, Option.elim])
    | some x =>
      erw [hx]
      obtain ⟨y, hy, t⟩ := T.procs n x hx
      obtain ⟨j, a, c, job, x⟩ := x; obtain ⟨j', a', c', job', x', w⟩ := y
      cases t.eq
      have hy' : (shade r P).procs[n]? = some _ := hy
      cases job with
      | keygen | reshare => exact T.same (by simp only [apply, if_neg hb, hy', Option.elim])
      | sign name B a =>
        dsimp only [Option.elim]
        cases hs : r.stored (·.sharing) j name with
        | none => erw [hs]; exact T.same (by simp only [apply, if_neg hb, hy', shade_stored, hs, Option.map, Option.elim])
        | some h =>
          erw [hs]
          simp only [apply, if_neg hb, hy', shade_stored, hs, Option.map, Option.elim]; rw [ghost_same (by simp)]
          exact ⟨trivial, rfl, T.cap, ⟨(List.length_set ..).trans (ln.trans (List.length_set ..).symm), T.len.2.trans (List.length_set ..).symm⟩,
            T.set hx { t with eq := rfl, fit := ⟨fun h => ⟨{ (t.fit.dealt h).1 with }, (t.fit.dealt h).2⟩⟩ }⟩
  | endorse j a k m =>
    simp only [Many.answer]; split <;> rename_i hb
    · exact coupled_pure fun v e => T.same (by simp only [apply]; exact if_pos hb)
    refine coupled_seed fun v e => ?_
    simp only [apply]; rw [if_neg (by exact hb), ghost_same (by rfl)]
    refine ⟨congrArg pure ?_, rfl, T.cap, T.len, T.procs⟩
    rw [real_put, drawn_put]
    exact (sg (fun y => by simp only [taken, place, Option.elim]) _ _ (digest_len κ g ..)).symm
  | receive j c old next b n =>
    simp only [Many.answer]
    cases ha : r.slot j (next.purpose (base κ g)) with
    | none => erw [ha]; exact coupled_pure fun v e => T.same (by simp only [apply]; erw [ha]; rfl)
    | some a =>
      have lt : a < K := (slot_lt ha).trans_le T.cap
      have ha' : (shade r P).slot j (next.purpose (base κ g)) = some a := ha
      erw [ha]; dsimp only [Option.elim]; split <;> rename_i h
      swap; exact coupled_pure fun v e => T.same (by simp only [apply, ha', Option.elim, shade_had]; exact if_neg h)
      refine coupled_seed fun v e => ?_
      simp only [apply, ha', Option.elim, shade_had, shade_held, held_held]
      rw [if_pos (by exact h), drawn_put,
        receive_ers (a := identity κ ids j (List.ofFn v)) (a' := mine κ ids j) rfl (kem_of lt) (sg fun y => by simp only [taken, place, Option.elim]) (digest_len κ g), ← real_put]
      dsimp only [Mach, machine, lk]
      cases receive _ _ _ _ _ _ _ _ with
      | error => exact ⟨rfl, by rw [ghost_same (by rfl)]; exact T⟩
      | ok y =>
        refine ⟨rfl, ?_⟩
        rw [ghost_same (by rfl)]
        refine ⟨?_, T.cap, T.len, T.procs⟩
        have fin (o : Option (Entry p Share)) : r.disk.map unlink ++ [⟨j, a, bare y.1, next, (o.map unlink).elim old.name (·.root),
            (o.map unlink).elim True (·.fit) ∧ Many.Fit κ ids next⟩] = (r.disk ++ [(⟨j, a, y.1, next, o.elim old.name (·.root),
            o.elim True (·.fit) ∧ Many.Fit κ ids next⟩ : Entry p Share)]).map unlink := by rw [List.map_append]; cases o <;> rfl
        simp only [shade, Except.map, List.find?_map]
        exact congrArg (fun D => (⟨r.seeds, P, D, r.gone, r.approved, r.leaving⟩ : Drawn.State p)) (fin _)
  | erase j name =>
    refine coupled_pure fun v e => ?_
    cases hs : r.stored (·.sharing) j name with
    | none => erw [hs]; exact T.same (by simp only [apply, shade_stored, hs, Option.map, Option.elim])
    | some h =>
      erw [hs]
      simp only [apply, shade_stored, hs, Option.map, Option.elim]; rw [ghost_same (by rfl)]
      exact ⟨trivial, rfl, T.cap, T.len, T.procs⟩
theorem logOf_ers (x : Member) : logOf (ers x) = logOf x := by
  unfold logOf gifted ers; cases x.phase <;> rfl
theorem Tie.won {u} (T : Tie κ s ids links r u) {NG N y} (h : Wins κ H E ids (Party.oracles κ (merge g s)) (·.sharing) logOf NG N y r) :
    Won κ g H E ids NG N y u.1 := by
  obtain ⟨d, hd, h1, h3, h4, h5, h6, h7⟩ := h
  have br : ¬ u.1.Broken Drawn.log d.root := fun b => h4 (by
    obtain ⟨n, a, y, hy, c⟩ := b
    obtain ⟨x, hx⟩ : ∃ x, r.procs[n]? = some x := ⟨_, List.getElem?_eq_getElem (T.len.1 ▸ (List.getElem?_eq_some_iff.1 hy).1)⟩
    obtain ⟨y', hy', t⟩ := T.procs n x hx
    cases hy.symm.trans hy'
    rw [T.eq] at a; rw [t.eq] at c
    exact ⟨n, a, x, hx, logOf_ers _ ▸ c⟩)
  have o : u.1.opened Drawn.log = r.opened logOf := by
    unfold State.opened; congr 1
    rw [List.flatMap_def, List.flatMap_def]; congr 1
    refine List.ext_getElem? fun n => ?_
    simp only [List.getElem?_map]
    cases hx : r.procs[n]? with
    | none => rw [List.getElem?_eq_none (T.len.1 ▸ List.getElem?_eq_none_iff.1 hx)]; rfl
    | some x => obtain ⟨y, hy, t⟩ := T.procs n x hx; rw [hy, t.eq]; simp only [Option.map_some, Drawn.log, logOf_ers]
  refine ⟨unlink d, ?_, h1, h3, br, ?_, by unfold State.born; rw [o]; exact h6, o ▸ h7⟩
  · rw [T.eq]; exact (List.find?_map (f := unlink) ..).trans (congrArg (Option.map unlink) hd)
  · rw [T.eq]; rintro ⟨_, hk, c⟩; obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hk; exact h5 ⟨k, hk', c⟩
end Gyre.Party.Many.Seeds
