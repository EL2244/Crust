import Refine.MoulinMajorityFull.Proof.BatchCheckedFlow
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.Draw
import Refine.MoulinMajorityFull.Proof.LinkK1Tail
import Refine.MoulinMajorityFull.Proof.LinkSendSpec
import Refine.MoulinMajorityFull.Proof.LocalArcsGood
import Refine.MoulinMajorityFull.Proof.Round
open Common Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem tail_first (K : Kem) (y : Landing G) (H : Here G) (l : Line) (hn : y.n = 0) (hb : H.bare = false)
    (hps : y.x.ps = []) :
    EndsR X.toTables (Here.takeTail K y) H l (.ok ((y.r, y.lst), tailOf H y [])) l := by
  have := k1_takeTail_ends K y H l hn hb (by simp [hps]) (by simp [hps, DecsOk])
  simpa [hps, decsFold] using this
theorem keyedKeys_nil (H : Here G) (x : Cut G) (hps : x.ps = []) : keyedKeys H x [] = H.keys := by
  funext j; simp [keyedKeys, keyedKeysAt, hps]

omit X in
theorem lookup_map_self {α β : Type} [BEq α] [LawfulBEq α] (l : List α) (f : α → β) (j : α) :
    (l.map fun a => (a, f a)).lookup j = if j ∈ l then some (f j) else none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases e : j = a
    · subst e; simp
    · simp [List.lookup, show (j == a) = false by simpa using e, ih, e]

theorem keyedRuns_eq (H : Here G) : keyedRuns H H.keys = keyRuns H := by
  funext j
  unfold keyedRuns keyRuns
  rw [lookup_map_self (f := fun j => (X.prfOf (H.keys j) "run" (H.l.sid :: (H.l.ends j).map H.l.task.part)).read 0 64)]
  split_ifs <;> rfl

omit X in
theorem linkIs_congr {x : link.Link} {H H' : Here G} {s : Stage} (h : LinkIs x H s) (et : H'.l.task = H.l.task)
    (eseat : H'.l.party = H.l.party) (en : H'.l.n = H.l.n) (erid : H'.l.sid = H.l.sid) (edg : H'.l.digest = H.l.digest)
    (estart : H'.l.start = H.l.start) (eat : H'.l.runBelow = H.l.runBelow) (ekeys : H'.keys = H.keys) (eruns : H'.runs = H.runs)
    (eseeds : H'.seeds = H.seeds) (ebare : H'.bare = H.bare) : LinkIs x H' s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h8, h9, ?_, ?_, ?_⟩
  · rw [et]; exact h1
  · rw [et, eseat]; exact h2
  · rw [et, eseat, ekeys, ebare]; exact h3
  · rw [en, erid]; exact h4
  · rw [en, edg]; exact h5
  · rw [estart, en]; exact h6
  · rw [en, et, eseat, eruns]; exact h7
  · rw [eseeds]; exact h10
  · rw [h11]; simp [modeOf, ebare]
  · rw [et, en, eat]; exact h12

theorem linkIs_tailOf {x : link.Link} {H : Here G} {s : Stage} (y : Landing G) (hps : y.x.ps = [])
    (h : LinkIs x { H with runs := keyRuns H } s) : LinkIs x (tailOf H y []) s := by
  refine linkIs_congr h rfl rfl rfl rfl rfl rfl rfl ?_ ?_ rfl rfl
  · simp [tailOf, keyedKeys_nil H y.x hps]
  · simp [tailOf, keyedKeys_nil H y.x hps, keyedRuns_eq]

omit X in
theorem cutAt_ps_nil {bare : Bool} {l : Link G} {common private' : Bytes} {x : Cut G}
    (h : cutAt bare l common private' = some x) (hs : ∀ f ∈ l.fields, f.sources l.task l.party = []) : x.ps = [] := by
  unfold cutAt at h
  simp only [Option.bind_eq_bind] at h
  have hnil : ∀ fs : List (MoulinMajority.Field G), (∀ f ∈ fs, f ∈ l.fields) →
      (fs.flatMap fun f => (f.sources l.task l.party).map fun y => (f, y)) = [] := by
    intro fs hfs
    rw [List.flatMap_eq_nil_iff]
    intro f hfm
    simp [hs f (hfs f hfm)]
  rw [hnil _ (by split <;> simp_all [List.mem_filter])] at h
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  simp

theorem first_meets (hG : G.Ok) {x : link.Link} {H : Here G} (hx : LinkIs x H .early) (hn : H.l.n = 0)
    (hb : H.bare = false) (htr : H.l.attempts = 0) (hfl : ∀ f ∈ H.l.task.rounds.getD 0 [], ∀ a, f.sources H.l.task a = [])
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task) (task : task.Task)
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {s : Outgoing G (PartyState G)}
    (hF : Round X.toTables fs dt H (s.body H.own) s.echo s.lists s.spread s.step)
    (hok : RoundOk H .early (s.body H.own) s.echo s.lists s.spread s.step) (hfit : FormFits fs H s.step)
    (htf : TradeFits fs H .early s.step) (hshort : ShortLine x.line)
    (hrk : Stage.early ≠ Stage.committed → ∀ (p : ℕ) (j : Party G), partyOfPlace H.l.task p = some j → j ∈ H.l.task.partners H.l.party →
      blockAt 64 p (bytes x.run_keys.val) = H.runs j) (hstart : H.l.start = 0)
    (hnon : (H.staged s.step).l.fields.head? = some .nonces)
    (hrid : ∀ (c : Slice U8) (ns : List Bytes), bytes c.val = ns.flatten → (∀ y ∈ ns, y.length = 64) →
      ns.length = (allParties H.l.task).length → task.rid c ⦃ r => bytes r.val = List.ofFn (X.hashOf "rid" (H.l.parts ++ ns)) ⦄)
    {β γ : Type} {κ : Broadcast G → (Party G → Vals) → PreCommit G β} {R : core.result.Result γ End → link.Link → Last β × Here G → Prop}
    {Kc : core.result.Result link.received.Received End × link.Link → Result (core.result.Result γ End × link.Link)}
    (hk : ∀ ld x' y H', LinkIs x' H' .early → ShortLine x'.line → HeadFrame H H' s.spread y → SendOut fs ld H' y →
      SendKept x x' H H' (s.body H.own) s.step y → y.x.ps = [] → ArcsGood (tailOf H' y []) → Meets X.toTables (·.line) endKind (Kc (.Ok ld, x')) ((earlyP (partyRole X.K) (κ y.r y.lst)).run (tailOf H' y [])) x'.line R)
    (herr : ∀ e L', Kc (.Err e, L') = ok (.Err e, L')) :
    Meets X.toTables (·.line) endKind (x.open task fs dt >>= Kc) ((earlyP (partyRole X.K) (.send s κ)).run H) x.line R := by
  refine meets_send_head_ends X.K (Q := fun d x' y H' => LinkIs x' H' .early ∧ ShortLine x'.line ∧ SendOut fs d H' y ∧
    HeadFrame H H' s.spread y ∧ SendKept x x' H H' (s.body H.own) s.step y) ?_ ?_ herr
  · refine meets_weaken (Link.open_kept_spec hG hx hn ht hnp hs task hF hok hfit htf hshort hrid hrk hstart hnon) (fun _ _ h => h) ?_
    rintro t x' v ⟨hx', hsl, ld, y, rfl, hv, hout, hfr, -, hkept⟩
    exact ⟨ld, y, rfl, hv, hx', hsl, hout, hfr, hkept⟩
  · rintro d x' y H' ⟨hx', hsl, hout, hfr, hkept⟩
    obtain ⟨kept, common, private', -, -, -, hcut⟩ := id hout
    have hy0 : y.n = 0 := hfr.n.trans hn
    have hps : y.x.ps = [] := by
      refine cutAt_ps_nil hcut fun f hf => ?_
      have e : ({ H'.l with n := y.n } : Link G).fields = H.l.task.rounds.getD 0 [] := by
        simp [Link.fields, hfr.attempts, htr, hfr.t, hy0]
      rw [e] at hf
      simpa [hfr.t] using hfl f hf _
    have hte := tail_first X.K y H' x'.line hy0 (hfr.bare.trans hb) hps
    exact ⟨tailOf H' y [], hte, fun hg => hk d x' y H' hx' hsl hfr hout hkept hps (learns_tail X.K hy0 H' _ hg _ _ hte.1)⟩

end Refine.MoulinMajorityFull.Batch
