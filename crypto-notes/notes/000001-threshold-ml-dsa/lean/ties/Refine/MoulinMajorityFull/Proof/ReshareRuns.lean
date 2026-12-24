import Refine.MoulinMajorityFull.Proof.ReshareJoinRun
import Refine.MoulinMajorityFull.Proof.ReshareRunOld
open Common _root_.Rust MoulinMajority
open moulin_majority_full.key_share moulin_majority_full.resharing
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std moulin_majority_full
variable {G : Setup} [X : MoulinMajority.Rust.Ext]

theorem hand_on_spec (ok : G.Ok) (h64 : System.Platform.numBits = 64) {x : link.Link} {H : Here G} {task1 : task.Task}
    {record1 : KeyShare} {new : Committee} {r : Saved} {d : Duty G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}
    (home : Bytes → Option ℕ) (hx : LinkIs x H .early) (hn : H.l.n = 0) (ht : AskedIs X.toTables home (asked task1) H.l.task)
    (hk : H.l.task = .reshare S key ρ) (hj : H.l.party ∈ S) (hd : ReshareDuty H record1 new r d) (hnew : H.l.task.receivers ≠ ∅)
    (hb : H.bare = false) (htr : H.l.attempts = 0) (htok : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    (hf : LinkFits H.l.task) (hkem : ∀ y, X.valid y = decide (X.K.key y)) (hct : ∀ y : Bytes, y.length = 1568 → X.K.ct y)
    (hout : x.line.out = none) (hhostl : x.line.host.isSome) (hshort : ShortLine x.line)
    (hled : x.passed.bv = 0) (henc : ∀ key c, (X.K.enc key c).1.length = 1568)
    (hbig : 1568 * (allParties H.l.task).length ≤ 2 ^ 25)
    (hshow : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (hparts : H.l.parts = (asked task1).parts) (hseats : task1.parties.val.length < 2 ^ 20)
    (hro : ∀ j ∈ H.l.task.parties, G.point j ≤ committeeSize (bytes record1.committee.val))
    (hrn : ∀ j ∈ H.l.task.receivers, G.point j ≤ committeeSize (bytes new.val))
    (hnh : ∀ nv, task1.new = some nv → bytes nv.val = X.hashed "cohort" [bytes new.val]) (hrt : committeeThreshold (bytes new.val) = G.threshold ρ)
    (hrk : x.run_keys.val = []) (hr0 : ∀ j, H.runs j = []) (hst : H.l.start = 0)
    (hdn : ∀ j, j ∉ H.l.task.parties → d.keys j = [])
    (hfit : r.Fits) (hpt : ∀ j ∈ H.l.task.parties, G.point j ≤ committeeSize r.committee) (hp1 : ∀ j, 1 ≤ G.point j) :
    Meets X.toTables (fun y : link.Link => y.line) endKind (reshare_old x task1 record1 new)
      ((reshareRun X.K d key ρ).run H) x.line
      (fun t y v => ∃ b, t = .Ok b ∧ v.1 = .last (bytes b.val) ∧ LinkIs y v.2 .committed) :=
  hand_on_try ok h64 home hx hn ht hk hj hd hnew hb htr htok hnp hs hf hkem hct hout hhostl hshort hled henc hbig hshow hparts hseats hro hrn hnh hrt hrk hr0 hst hdn hfit hpt hp1

theorem join_on_spec (ok : G.Ok) (h64 : System.Platform.numBits = 64) {x : link.Link} {H : Here G} {task1 : task.Task}
    {joining : approval.Joining} {d : Duty G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}
    (home : Bytes → Option ℕ) (hx : LinkIs x H .early) (hn : H.l.n = 0) (ht : AskedIs X.toTables home (asked task1) H.l.task)
    (hk : H.l.task = .reshare S key ρ) (hj : H.l.party ∉ S) (hd : JoinDuty H task1 joining d) (hnew : H.l.task.receivers ≠ ∅)
    (hb : H.bare = false) (htr : H.l.attempts = 0) (htok : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    (hf : LinkFits H.l.task) (hkem : ∀ y, X.valid y = decide (X.K.key y)) (hct : ∀ y : Bytes, y.length = 1568 → X.K.ct y)
    (hout : x.line.out = none) (hhostl : x.line.host.isSome) (hshort : ShortLine x.line)
    (hled : x.passed.bv = 0) (henc : ∀ key c, (X.K.enc key c).1.length = 1568)
    (hbig : 1568 * (allParties H.l.task).length ≤ 2 ^ 25)
    (hshow : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (hparts : H.l.parts = (asked task1).parts) (hseats : task1.parties.val.length < 2 ^ 20)
    (hro : ∀ j ∈ H.l.task.parties, G.point j ≤ committeeSize (bytes joining.old.val))
    (hrn : ∀ j ∈ H.l.task.receivers, G.point j ≤ committeeSize (bytes joining.new.val))
    (hrk : x.run_keys.val = []) (hr0 : ∀ j, H.runs j = []) (hst : H.l.start = 0)
    (hkey : KeyIs X.toTables joining.key.val key.rho key.t) (hgap : Gapless G)
    (hNn : committeeSize (bytes joining.new.val) = H.l.task.receiverList.length) (hon : ∀ j ∈ G.members (G.committee H.l.party), j ∈ H.l.task.receiverList)
    (hcount : #(G.members (G.committee H.l.party)) = H.l.task.receiverList.length) :
    Meets X.toTables (fun y : link.Link => y.line) endKind (join_on x task1 joining)
      ((reshareRun X.K d key ρ).run H) x.line
      (fun t y v => ∃ b, t = .Ok b ∧ v.1 = .done (bytes b.val) ∧ LinkIs y v.2 .committed) :=
  join_on_try ok h64 home hx hn ht hk hj hd hnew hb htr htok hnp hs hf hkem hct hout hhostl hshort hled henc hbig hshow hparts hseats hro hrn hrk hr0 hst hkey hgap hNn hon hcount

end Refine.MoulinMajorityFull
