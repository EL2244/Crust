import Refine.MoulinMajorityFull.Proof.LinkSendKept
open Common _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem Link.send_clear_spec (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hn : H.l.n ≠ 0)
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {b : Message G} {echo : Finset (Party G)}
    {lists spread : Bool} {step : Step} (hF : RoundC X.toTables fs dt H b echo lists spread step)
    (hok : RoundOkS H s b echo lists spread step) (hfit : FormFits fs H step) (htf : TradeFits fs H s step)
    (hshort : ShortLine x.line) :
    Meets X.toTables (·.line) endKind (x.exchange fs dt) (StateT.run (Here.sendHead b echo lists spread step) H) x.line
      (fun t x' v => LinkIs x' v.2 s ∧ ShortLine x'.line ∧ ∃ ld y, t = .Ok ld ∧ v.1 = Last.done y ∧ SendOutC fs ld v.2 y ∧
        HeadFrame H v.2 spread y ∧ TagsPass X.toTables H b echo lists spread step y ∧ SendKept x x' H v.2 b step y ∧
        ∀ e ∈ ld.held.val, e.val = []) :=
  meets_weaken (send_kept_spec' ok hx hn ht hnp hs hF hok hfit htf hshort) (fun _ _ h => h)
    fun _ _ _ ⟨a, b, ld, y, h1, h2, h3, h4, h5, h6, h7, _⟩ => ⟨a, b, ld, y, h1, h2, h3, h4, h5, h6, h7⟩

theorem Link.send_kept_spec (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hn : H.l.n ≠ 0)
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {b : Message G} {echo : Finset (Party G)}
    {lists spread : Bool} {step : Step} (hF : Round X.toTables fs dt H b echo lists spread step) (hok : RoundOk H s b echo lists spread step)
    (hfit : FormFits fs H step) (htf : TradeFits fs H s step) (hshort : ShortLine x.line) :
    Meets X.toTables (·.line) endKind (x.exchange fs dt) (StateT.run (Here.sendHead b echo lists spread step) H) x.line
      (fun t x' v => LinkIs x' v.2 s ∧ ShortLine x'.line ∧ ∃ ld y, t = .Ok ld ∧ v.1 = Last.done y ∧ SendOut fs ld v.2 y ∧ HeadFrame H v.2 spread y ∧
        TagsPass X.toTables H b echo lists spread step y ∧ SendKept x x' H v.2 b step y) :=
  meets_weaken (send_kept_spec' ok hx hn ht hnp hs hF.toC hok.weak hfit htf hshort) (fun _ _ h => h)
    fun _ _ _ ⟨a, b, ld, y, h1, h2, h3, h4, h5, h6, _⟩ =>
      ⟨a, b, ld, y, h1, h2, h3.plain (by rw [h6.fields]; exact hF.fields.choose_spec), h4, h5, h6⟩

theorem Link.send_held_spec (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hn : H.l.n ≠ 0)
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {b : Message G} {echo : Finset (Party G)}
    {lists spread : Bool} {step : Step} (hF : Round X.toTables fs dt H b echo lists spread step) (hok : RoundOk H s b echo lists spread step)
    (hfit : FormFits fs H step) (htf : TradeFits fs H s step) (hshort : ShortLine x.line) :
    Meets X.toTables (·.line) endKind (x.exchange fs dt) (StateT.run (Here.sendHead b echo lists spread step) H) x.line
      (fun t x' v => LinkIs x' v.2 s ∧ ShortLine x'.line ∧ ∃ ld y, t = .Ok ld ∧ v.1 = Last.done y ∧ SendOut fs ld v.2 y ∧ HeadFrame H v.2 spread y ∧
        TagsPass X.toTables H b echo lists spread step y ∧ SendKept x x' H v.2 b step y ∧ ∀ e ∈ ld.held.val, e.val = []) :=
  meets_weaken (send_kept_spec' ok hx hn ht hnp hs hF.toC hok.weak hfit htf hshort) (fun _ _ h => h)
    fun _ _ _ ⟨a, b, ld, y, h1, h2, h3, h4, h5, h6, h7, _⟩ =>
      ⟨a, b, ld, y, h1, h2, h3.plain (by rw [h6.fields]; exact hF.fields.choose_spec), h4, h5, h6, h7⟩

theorem Link.open_kept_spec (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hn : H.l.n = 0)
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task) (task : task.Task)
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {b : Message G} {echo : Finset (Party G)}
    {lists spread : Bool} {step : Step} (hF : Round X.toTables fs dt H b echo lists spread step) (hok : RoundOk H s b echo lists spread step)
    (hfit : FormFits fs H step) (htf : TradeFits fs H s step) (hshort : ShortLine x.line)
    (hrid : ∀ (c : Slice U8) (ns : List Bytes), bytes c.val = ns.flatten → (∀ y ∈ ns, y.length = 64) →
      ns.length = (allParties H.l.task).length → task.rid c ⦃ r => bytes r.val = List.ofFn (X.hashOf "rid" (H.l.parts ++ ns)) ⦄)
    (hruns : s ≠ .committed → ∀ p j, partyOfPlace H.l.task p = some j → j ∈ H.l.task.partners H.l.party →
      blockAt 64 p (bytes x.run_keys.val) = H.runs j)
    (hstart : H.l.start = 0) (hnon : (H.staged step).l.fields.head? = some .nonces) :
    Meets X.toTables (·.line) endKind (x.open task fs dt) (StateT.run (Here.sendHead b echo lists spread step) H) x.line
      (fun t x' v => LinkIs x' v.2 s ∧ ShortLine x'.line ∧ ∃ ld y, t = .Ok ld ∧ v.1 = Last.done y ∧ SendOut fs ld v.2 y ∧ HeadFrame H v.2 spread y ∧
        TagsPass X.toTables H b echo lists spread step y ∧ SendKept x x' H v.2 b step y) := by
  exact Link.open_kept_spec' ok hx hn ht hnp hs task hF hok hfit htf hshort hrid hruns hstart hnon
end Refine.MoulinMajorityFull
