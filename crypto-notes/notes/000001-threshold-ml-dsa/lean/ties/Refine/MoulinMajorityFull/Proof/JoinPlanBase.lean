import Refine.MoulinMajorityFull.Proof.JoinPlanTests
import Refine.MoulinMajorityFull.Proof.JoinTakeCover
import MoulinMajority.Proof.Approvals.WireNonce
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Send
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} (X : Tables) (K : Kem)

abbrev headed (H : Here G) (c : Bytes) (x : Cut G) : Here G := { H with l := headLink X c H x }
abbrev landing (H : Here G) (c : Bytes) (x : Cut G) : Landing G := ⟨H.l.n, x, commonL X H x c, headList X c H x⟩
structure Stands (t : MoulinMajority.Task G) (r : RunOf G) (H : Here G) : Prop where
  (task : H.l.task = t) (party : H.l.party = r.party) (bare : H.bare = false)
  (kind : match t with
    | .keygen _ => r.kind = 1 | .batch .. => r.kind = 2 ∨ r.kind = 5 | .reshare .. => r.kind = if r.party ∈ t.parties then 3 else 4)
  (run : r.kind ≠ 5 → H.l.attempts = 0 ∧ H.l.n + 1 = r.round ∧ H.l.parts = r.parts ∧
    (H.l.n ≠ 0 → H.l.sid = r.sid ∧ H.l.digest = r.transcript) ∧ ∀ y ∈ H.seeds, y.length = 64)
  (online : r.kind = 5 → H.l.n + 1 = H.l.start + r.round ∧ 3 ≤ H.l.start ∧ 1 ≤ r.round ∧ H.l.attempts = r.attempts ∧ r.attempts ≠ 0 ∧
    (4 ≤ r.round → H.l.live = r.live))
def After (view : β → Ending) (d : Duty G) (t : MoulinMajority.Task G) (I : RunOf G → Cont G β → Prop) (r : RunOf G) (c p : Bytes)
    (on : Host → Next (Except Halt (β × Here G))) (h : Host) : Prop :=
  let r' := r.heard X c p
  let sends (h : Host) := ∃ m k' l', on h = .wait (some m) k' l'
  match on h with
  | .wait m k' l' => I (r'.kept t (m.getD [])) k' ∧ ¬ r.Final ∧ (m.getD []).length ≠ 1 ∧
      (r.kind = 5 ∨ r.Stores ∨ r.Wide → m.getD [] ≠ []) ∧ ∃ h₁, l'.host = some h₁ ∧
      if r.Stores then h.fault 2 = true ∧ Wrote X d r' h h₁ else if r.Wide then h.Gives ∧ h₁ = (h.aim 3).fresh.2 else h₁ = h
  | .done (.ok (v, H')) l' => l'.host = some h ∧ (view v).shown.length ≠ 1 ∧ (r.Tested → r.Fit t c p) ∧
      match view v with
      | .report b => r.Reports ∧ b = r'.report.write
      | .ready y _ => r.kind = 2 ∧ r.round = readyAt ∧ H'.l.sid = r'.sid ∧ (∀ τ, 32 ≤ τ → y.image τ = none) ∧ r.Readied t H' y
      | .reshared _ => r.kind = 3 ∧ r.round = resharedAt
      | .online m => r.kind = 5 ∧ (r.round = 3 ∧ m = none ∨ r.round = 5)
  | .done (.error .fail) l' => l'.host = some h ∧ l'.left = none ∧ (r.Tested → ¬ r.Fit t c p) ∧ ¬ r.Reports
  | .done (.error .source) l' => r.Wide ∧ ¬ (h.Gives ∧ h.Draws X) ∧ (∀ h', h'.Gives → h'.Draws X → sends h') ∧
      ∃ h₁, l'.host = some h₁ ∧ h₁.sound = false ∧ h₁.files = h.files ∧ h₁.seed = h.seed
  | .done (.error .disk) l' => r.Stores ∧ (¬ h.Refuses r.storedUnder → h.fault 2 = false ∧ sends { h with fault := fun _ => true } ∧
      ∃ h₁, l'.host = some h₁ ∧ Wrote X d r' h h₁)
  | _ => False

variable {X K} {t : MoulinMajority.Task G} {r : RunOf G} {H : Here G} {c p : Bytes} {x : Cut G}
theorem turn_of {view : β → Ending} {d I} {k : Cont G β} {φ} {go : Broadcast G × (Party G → Vals) → Run G β} (hS : Stands t r H) (ok : t.Ok)
    (hk : ∀ p, k (some (c, p, φ)) = Run.prog (Here.take K c p >>= go) H)
    (t2 : r.Tested → ∀ x, Cuts X H c p x → ¬ headT2 X c H x)
    (last : r.Reports → H.lists = false ∧ ∃ w A B, H.l.fields = [.echo w A B])
    (after : ∀ p x, Cuts X H c p x → ¬ headT2 X c H x → ∀ h : Host, h.sound = true → After X view d t I r c p
      (fun h => next X (Run.prog (Here.takeTail K (landing X H c x) >>= go) (headed X H c x)) (stepLine h)) h)
    (h : Host) (hs : h.sound = true) : Turn X view d t I r k c p φ h := by
  have pass (p x) (hc : Cuts X H c p x) (h : Host) : next X (k (some (c, p, φ))) (stepLine h) =
      next X (Run.prog (headRest c H x (badOf X H.l H x) >>= fun y => Here.takeTail K y >>= go) H) (stepLine h) := by
    rw [hk]
    rcases tests_cases (X := X) (c := c) (p := p) K hS.bare go (stepLine h) with ⟨-, -, no⟩ | ⟨x', hc', e⟩
    · exact absurd hc (no x)
    · obtain rfl := Option.some.inj (hc.1.symm.trans hc'.1); exact e
  have good (p x) (hc : Cuts X H c p x) (a : ¬ headT2 X c H x)
      (b : ((H.echo.erase H.l.party).filter (· ∈ badOf X H.l H x)).min = none) (h : Host) : next X (k (some (c, p, φ))) (stepLine h) =
      next X (Run.prog (Here.takeTail K (landing X H c x) >>= go) (headed X H c x)) (stepLine h) :=
    (pass p x hc h).trans (head_ok X c H x _ _ _ _ _ _ (headOut_ok X c H x _ _ a b))
  have kinds : (H.l.task.attempts = 0 → ¬ r.Tested) ∧ (H.l.task.attempts ≠ 0 → r.kind = 2 ∨ r.kind = 5) := by
    have := hS.kind
    rw [hS.task]
    unfold RunOf.Tested
    cases t with
    | keygen => exact ⟨fun _ => by dsimp only at this; omega, fun z => absurd rfl z⟩
    | batch S key n =>
      obtain ⟨K, k, w⟩ := n
      exact ⟨fun z => by have : 4 ≤ K := ok.2.2.2.1; have : K = 0 := z; omega, fun _ => this⟩
    | reshare => exact ⟨fun _ => by dsimp only at this; split at this <;> omega, fun z => absurd rfl z⟩
  have lists (R : r.Reports) (x) : ¬ headT2 X c H x := fun u => absurd ((last R).1.symm.trans u.1) nofun
  unfold Turn
  dsimp only
  rcases tests_cases (X := X) (c := c) (p := p) K hS.bare go (stepLine h) with ⟨e, no, -⟩ | ⟨x, hc, -⟩
  · rw [← hk] at e no
    rw [e]; exact ⟨rfl, rfl, fun v => absurd v no⟩
  by_cases a : headT2 X c H x
  · rw [pass p x hc h, head_err X c H x _ _ _ _ _ (headOut_t2 X c H x _ _ a)]
    exact ⟨rfl, rfl, fun _ => ⟨fun T => absurd a (t2 T x hc), fun R => absurd a (lists R x)⟩⟩
  rcases b : ((H.echo.erase H.l.party).filter (· ∈ badOf X H.l H x)).min with _ | j
  · have := after p x hc a h hs
    simp only [After, ← good p x hc a b] at this
    rcases e : next X (k (some (c, p, φ))) (stepLine h) with ⟨(_ | _ | _ | _ | _) | ⟨v, H'⟩, l'⟩ | _ | _ | _ <;>
      rw [e] at this <;> first | exact this | exact this.elim | skip
    exact ⟨this.1, this.2.1, fun _ => ⟨this.2.2.1, fun R => absurd R this.2.2.2⟩⟩
  have o := headOut_t4 X c H x _ (stepLine h) j a b
  by_cases z : H.l.task.attempts = 0
  · rw [if_pos z] at o
    rw [pass p x hc h, head_err X c H x _ _ _ _ _ o]
    refine ⟨rfl, rfl, fun _ => ⟨fun T => absurd T (kinds.1 z), fun R => ?_⟩⟩
    obtain ⟨w, A, B, hf⟩ := (last R).2
    obtain ⟨p', x', hc', -, none⟩ := retag hc hf
    have := after p' x' hc' (lists R x') h hs
    simp only [After, ← good p' x' hc' (lists R x') (by rw [none]; simp; rfl)] at this
    refine ⟨p', ?_⟩
    rcases e : next X (k (some (c, p', φ))) (stepLine h) with ⟨(_ | _ | _ | _ | _) | v, l'⟩ | _ | _ | _ <;> rw [e] at this
    · exact absurd R this.2.2.2
    · exact this.elim
    · exact this.elim
    · have := this.1; unfold RunOf.Reports RunOf.Wide storesAt wideAt at *; split at R <;> omega
    · have := this.1; unfold RunOf.Reports RunOf.Stores at *; omega
    · exact ⟨_, _, rfl⟩
    · exact absurd (.inl R) this.2.1
    all_goals exact this.elim
  · rw [if_neg z] at o
    rw [pass p x hc h, head_err X c H x _ _ _ _ _ o]
    exact ⟨rfl, kinds.2 z, _, rfl⟩
omit K in
theorem heard_eq (r : RunOf G) (c p : Bytes) : r.heard X c p =
    { r with sid := (r.heard X c p).sid, transcript := (r.heard X c p).transcript, rho := (r.heard X c p).rho, t := (r.heard X c p).t } := by
  unfold RunOf.heard RunOf.keyed
  dsimp only
  split_ifs <;> rfl
theorem Stands.digest (hS : Stands t r H) (ok : t.Ok) (hk : r.kind ≠ 5) (hx : H.l.cut c p = some x) :
    (r.heard X c p).sid = (headLink X c H x).sid ∧ (r.heard X c p).transcript = (headLink X c H x).digest := by
  obtain ⟨z, n, parts, old, -⟩ := hS.run hk
  have e : (r.heard X c p).sid = (if r.round = 1 then List.ofFn (X.hashOf "rid" (r.parts ++
      pieces (.replicate (c.length / 64) 64) c)) else r.sid) ∧ (r.heard X c p).transcript =
      List.ofFn (X.hashOf "view" [if r.round = 1 then (r.heard X c p).sid else r.transcript, c]) := by
    unfold RunOf.heard RunOf.keyed
    rw [if_neg hk]
    dsimp only
    split_ifs <;> exact ⟨rfl, rfl⟩
  have rid : (r.heard X c p).sid = sidOf X H.l x := by
    rw [e.1, sidOf]
    by_cases o : H.l.n = 0
    · rw [if_pos (by omega), if_pos o, Approvals.Wire.nonces_eq (hS.task ▸ ok) o z hx, parts]; rfl
    · rw [if_neg (by omega), if_neg o, (old o).1]
  refine ⟨rid, ?_⟩
  rw [e.2, rid]
  show _ = dgOf X H.l x c
  unfold dgOf
  by_cases o : H.l.n = 0
  · rw [if_pos (by omega), if_pos o]; rfl
  · rw [if_neg (by omega), if_neg o, (old o).2]; rfl

theorem Stands.next (hS : Stands t r H) (ok : t.Ok) (hx : H.l.cut c p = some x) {H' : Here G} (m : Bytes)
    (l : H'.l = { headLink X c H x with
      runBelow := H'.l.runBelow, live := H'.l.live, taken := H'.l.taken, last := H'.l.last, picks := H'.l.picks })
    (seeds : H'.seeds = H.seeds) (bare : H'.bare = H.bare)
    (live : r.kind = 5 → (r.round = 3 → H'.l.live = liveOf t r.party m) ∧ (4 ≤ r.round → H'.l.live = H.l.live))
    (hpass : ¬ (t.slots ≠ 0 ∧ r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt) := by first | assumption | exact fun h => h.1 rfl) :
    Stands t ((r.heard X c p).kept t m) H' := by
  have e : (r.heard X c p).kept t m = { r.heard X c p with
      round := r.round + 1, named := ((r.heard X c p).kept t m).named,
      live := if r.kind = 5 ∧ r.round = 3 then liveOf t r.party m else r.live } := by
    rw [heard_eq]; unfold RunOf.kept RunOf.Stores
    dsimp only
    split_ifs with a b
    all_goals first | rfl | (exfalso; omega) | exact (hpass ‹_›).elim
  have k : ((r.heard X c p).kept t m).kind = r.kind := by rw [e, heard_eq]
  have s : ((r.heard X c p).kept t m).party = r.party := by rw [e, heard_eq]
  refine ⟨l ▸ hS.task, s ▸ l ▸ hS.party, bare.trans hS.bare, by rw [k, s]; have := hS.kind; cases t <;> exact this, fun a => ?_, fun a => ?_⟩
  · obtain ⟨z, n, parts, -, sd⟩ := hS.run (k ▸ a)
    have d := hS.digest (X := X) ok (k ▸ a) hx
    rw [e, l]
    exact ⟨z, congrArg (· + 1) n, by rw [heard_eq]; exact parts, fun _ => ⟨d.1.symm, d.2.symm⟩, seeds ▸ sd⟩
  · have a := k ▸ a
    obtain ⟨n, st, f, tr, nz, lv⟩ := hS.online a
    have u : H'.l.n = H.l.n + 1 ∧ H'.l.start = H.l.start ∧ H'.l.attempts = H.l.attempts := by rw [l]; exact ⟨rfl, rfl, rfl⟩
    rw [e, heard_eq]
    refine ⟨by dsimp only; omega, by omega, by dsimp only; omega, u.2.2.trans tr, nz, fun g => ?_⟩
    dsimp only at g ⊢
    by_cases three : r.round = 3
    · rw [if_pos ⟨a, three⟩]; exact (live a).1 three
    · rw [if_neg fun b => three b.2, (live a).2 (by omega)]; exact lv (by omega)

theorem message_ends (b : Message G) (bare : H.bare = false) (hn : H.l.attempts = 0 → H.l.n ≠ 0 ∧ ∀ y ∈ H.seeds, y.length = 64) :
    ∃ m, (∀ L, EndsP X (H.message b) L (.ok m) L) ∧ m.length ≠ 1 ∧ ∀ f, H.l.fields = [f] → H.l.party ∈ f.senders H.l.task →
      match f with
      | .echo .. => m.length = (f.entry H.l.task H.l.party).size + 32 * (f.targets H.l.task H.l.party).length
      | .batched _ z => m.length = Form.size [z] + 32 * (f.targets H.l.task H.l.party).length
      | .sum _ z => m.length = z.size
      | _ => True := by
  obtain ⟨m, u, e⟩ := message_gives (X := X) H b bare hn
  exact ⟨m, e, u⟩

theorem not_headT2 (hc : Cuts X H c p x) (spread : H.spread = false) {w A B z more} (hf : H.l.fields = [.echo w A B z more])
    (nodup : A.Nodup) (hA : H.l.party ∈ A) (hv : cut (Form.span (Field.entry H.l.task H.l.party (.echo w A B z more)))
      (H.l.last.entry H.l.party) = H.l.last.entry H.l.party) : ¬ headT2 X c H x := by
  rintro ⟨-, ne⟩
  apply ne
  obtain ⟨hx, same⟩ := hc
  obtain ⟨y, hy, ey⟩ : ∃ y, x.listed H.l.party = some y ∧ y.1 = .echo w A B z more := by
    cases hy : x.listed H.l.party with
    | some y => exact ⟨y, rfl, by simpa [hf] using (listed_sends hx hy).1⟩
    | none =>
      exfalso
      unfold Link.cut at hx
      simp only [hf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
      obtain ⟨cb, hcb, pb, -, rfl⟩ := hx
      have len := cutBy_length hcb
      obtain ⟨i, hi, ei⟩ := List.getElem_of_mem hA
      simp only [Cut.listed, Option.map_eq_none_iff, List.find?_eq_none] at hy
      simp [Field.common, Field.senders] at len
      refine hy ((.echo w A B z more, some H.l.party), cb[i]'(by omega)) ?_ (by simp)
      refine List.mem_iff_getElem.2 ⟨i, by simp [Field.common, Field.senders]; omega, ?_⟩
      simp [Field.common, Field.senders, List.getElem_append_left, hi, ei]
  have e := (same y hy ⟨[], none, [], none, none, false⟩).2
  rw [ey] at e
  have e : MoulinMajority.pack (Field.entry H.l.task H.l.party (.echo w A B z more)) (H.l.last.entry H.l.party) = y.2 :=
    Except.ok.inj (Next.done.inj e).1
  simp only [spread, Bool.false_eq_true, if_false, commonL, Link.common, hy, Option.elim, ey, ← e]
  rw [Byte.unpack_pack]; exact hv

end Refine.MoulinMajorityFull.Send
