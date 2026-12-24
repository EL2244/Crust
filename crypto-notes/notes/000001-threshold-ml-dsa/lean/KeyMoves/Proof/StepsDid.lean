import KeyMoves.Proof.StepsNext

/-! # What each act does to the state: the tests that passed and the new state -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} (D : Design T) (C : Picks T) (k : ℕ → T.V)

/-- The act passed in the state `st` and gave this state. Values that come from the table are left open. -/
inductive Did (st : State T) : Act T → State T → Prop
  | enter {p K j} (named : D.named p = false) (free : (st.place p).seat = none) (line : K.line j = some (p, p))
      (home : (K.setting, K.epoch) = D.home p) (adm : K.Admissible D) : Did st (.enter p K j) (st.put p { st.place p with seat := some (K, j) })
  | bear {g b key} (free : st.births g = none) (len : b.zero.length = b.degree D + 1) (zero : b.zero.head? = some 0) :
      Did st (.bear g b key) { st with births := update st.births g (some b) }
  | keepFirst {p g j b} (sits : st.Sits D p b.K j) (birth : st.births g = some b) (gen : (st.place p).gen = none)
      (kind : b.kind = if D.large b.K.setting.profile then .pairs else .whole)
      (made : b.dealer = false → b.L = b.K.all ∧ ∃ s ∈ (st.place p).setups (suOf D b.K b.kind b.L b.heard b.list), s.admitted = true) :
      Did st (.keepFirst p g) (st.put p { st.place p with firsts := update (st.place p).firsts (b.kid D g) (some (g, b.point D C (k g) j)) })
  | badPoint {p g j b} (birth : st.births g = some b) (kept : ((st.place p).firsts (b.kid D g)).isSome) (bad : j ∈ b.K.bad D) : Did st (.badPoint p g j) st
  | publish {σ G} (free : st.gens σ = none) (held : ∀ j ∈ G.first.all, Sound D st G.first j →
      ∃ x ∈ G.first.line j, ((st.place x.1).firsts G.kid).map (·.1) = some G.key) : Did st (.publish σ G) { st with gens := update st.gens σ (some G) }
  | genesisFirst {p G j v} (gens : st.gens (D.home p).1 = some G) (named : D.named p = false) (gen : (st.place p).gen = none)
      (profile : G.profile = (D.home p).1.profile) (seat : (st.place p).seat = some (G.first, j)) (first : (st.place p).firsts G.kid = some (G.key, v)) :
      Did st (.takeGenesis p) { st.put p { st.place p with gen := some G, firsts := fun _ => none, rows := [(G.kid, ⟨v, none⟩)] } with
        past.stored := (p, G.first, j, G.kid, G.key) :: st.past.stored }
  | genesisLater {p G} (gens : st.gens (D.home p).1 = some G) (named : D.named p = false) (gen : (st.place p).gen = none)
      (profile : G.profile = (D.home p).1.profile) (seat : (st.place p).seat.map (·.1) ≠ some G.first) (epoch : (D.home p).2 ≠ 0)
      (first : (st.place p).firsts G.kid = none) : Did st (.takeGenesis p) (st.put p { st.place p with gen := some G, firsts := fun _ => none })
  | invite {p v new j point r} (sits : st.Sits D p (v.side new) j) (me : (⟨new, j⟩ : Role) ∈ v.invited) (old : (v.side false).Admissible D)
      (young : (v.side true).Admissible D) (lines : ∀ l ∈ v.invited, ((v.side l.new).line l.index).isSome) (loads : (st.place p).Loads v new point)
      (run : r = (st.place p).fresh D p v ⟨new, j⟩ point) :
      Did st (.invite p v new) ((st.put p { (st.place p).keep ((v.peers ⟨new, j⟩).map fun l => (v.side l.new, l.index)) with
        runs := update (st.place p).runs (st.place p).count (some r) }).sign D p
        ((v.peers ⟨new, j⟩).map fun l => .leaf v (p, (st.place p).count) ((st.place p).leaf D p v ⟨new, j⟩ l)))
  | hear {p n list leaf r r'} (live : st.Live D p n r) (next : r.Next D st p n (.hear p n list leaf) r') :
      Did st (.hear p n list leaf) ((st.putRun p n (some r')).sign D p ((r.fails D p list leaf).map fun y => .dispute r.invite y.2 (leaf y.1)))
  | openCoins {p n l r r' a} (live : st.Live D p n r) (next : r.Next D st p n (.openCoins p n l) r') (out : r.out l = some a) :
      Did st (.openCoins p n l) ((st.put p { st.place p with
        kept := fun K' j => ((st.place p).kept K' j).filter fun m => Key.kept p K' j m ≠ a.ct.secret
        runs := update (st.place p).runs n (some r') }).show [a.ct.secret])
  | takeTask {p n t r r'} (live : st.Live D p n r) (next : r.Next D st p n (.takeTask p n t) r') : Did st (.takeTask p n t) (st.putRun p n (some r'))
  | disclose {p n K j r} (sits : st.Sits D p K j) (run : (st.place p).runs n = some r) (low : 2 ≤ r.step) (high : r.step < 7) :
      Did st (.disclose p n) (st.quit p n r (r.early D p n K j ++ r.cast.filterMap fun l => (r.out l).map (·.half)))
  | complain {p n l r a} (live : st.Live D p n r) (out : r.out l = some a) (me : r.me.new = false) (cast : l ∈ r.cast) (waits : r.Waits) :
      Did st (.complain p n l) (st.quit p n r [a.tagKey])
  | send {p n r r' K kind I y} (live : st.Live D p n r) (next : r.Next D st p n (.send p n) r') (invite : r.invite = .setup K kind I)
      (forest : y = D.forest K kind r.sets.1) : Did st (.send p n) (((st.putRun p n (some r')).wrap ((r.takers y).map (r.partFor D y))).tag D
        (r.tags 2 ((r.takers y).map fun x => (⟨false, x⟩, .part (r.partFor D y x)))))
  | roots {p n part r r'} (live : st.Live D p n r) (next : r.Next D st p n (.roots p n part) r') : Did st (.roots p n part) (st.putRun p n (some r'))
  | accept {p n list r K kind I su} (live : st.Live D p n r) (step : r.step = 4) (invite : r.invite = .setup K kind I)
      (all : list.map Prod.fst = pairs r.sets.1) (own : ∀ l ∈ r.sets.1.erase r.me.index, r.entry D (D.forest K kind r.sets.1) l ∈ list)
      (name : su = D.H (.su r.rid list)) :
      Did st (.accept p n list) { (st.put p { st.place p with
          runs := update (st.place p).runs n none, setups := update (st.place p).setups su (some (r.written D K kind)) }).sign D p
          [.claim K r.me.index .accept su] with
        past.accepted := update st.past.accepted su (update (st.past.accepted su) r.me.index (some (r.written D K kind))) }
  | admit {p kind L heard list K j s su} (sits : st.Sits D p K j) (name : su = suOf D K kind L heard list) (setup : (st.place p).setups su = some s)
      (signed : ∀ l ∈ L, st.Signed D K l (.claim K l .accept su)) : Did st (.admit p kind L heard list)
      { st.put p { st.place p with setups := update (st.place p).setups su (some { s with admitted := true }) } with past.admitted := su :: st.past.admitted }
  | dropSetup {p su K j} (sits : st.Sits D p K j) : Did st (.dropSetup p su) (st.put p { st.place p with
      setups := update (st.place p).setups su none, works := fun kid => ((st.place p).works kid).filter (·.su ≠ su)
      salt := (st.place p).salt.filter (·.2.2 ≠ su), loads := fun name => ((st.place p).loads name).filter (·.order.su ≠ su) })
  | deal {p n r r'} (live : st.Live D p n r) (next : r.Next D st p n (.deal p n) r') : Did st (.deal p n) (st.putRun p n (some r'))
  | bindNew {p n seeds got r r' old new} (live : st.Live D p n r) (next : r.Next D st p n (.bind p n seeds got) r') (rows : r.Rows old new)
      (me : r.me.new = true) : Did st (.bind p n seeds got)
      { (st.putRun p n (some r')).tag D (r'.tags 3 ((roles r.sets.1 ∅).map (·, .seals ((r.binds D p new r'.row).map fun y => (y.1, .honest y.2.1))))) with
        bound := st.bound ++ (r.binds D p new r'.row).map (·.2) }
  | bindOld {p n seeds got r r'} (live : st.Live D p n r) (next : r.Next D st p n (.bind p n seeds got) r') (me : r.me.new = false) :
      Did st (.bind p n seeds got) ((st.putRun p n (some r')).tag D (r'.tags 3 (r.others.map (·, .empty))))
  | openCoin {p n hash r r'} (live : st.Live D p n r) (next : r.Next D st p n (.openCoin p n hash) r') :
      Did st (.openCoin p n hash) (st.putRun p n (some r'))
  | combine {p n c r r'} (live : st.Live D p n r) (next : r.Next D st p n (.combine p n c) r') : Did st (.combine p n c) (st.putRun p n (some r'))
  | commit {p n c row r r'} (live : st.Live D p n r) (next : r.Next D st p n (.commit p n c row) r') :
      Did st (.commit p n c row) ((st.putRun p n (some r')).tag D (r'.tags 6 (r.others.map (·, .empty))))
  | openShare {p n r r' old new} (live : st.Live D p n r) (next : r.Next D st p n (.openShare p n) r') (rows : r.Rows old new) :
      Did st (.openShare p n) ((st.putRun p n (some r')).tag D
        (r.tags 7 (r.others.map fun l => (l, .vec ((D.at p).spread (old.f + 1) (r.point - r.mask.1) l.index)))))
  | echoShare {p n c r r'} (live : st.Live D p n r) (next : r.Next D st p n (.echoShare p n c) r') :
      Did st (.echoShare p n c) ((st.putRun p n (some r')).tag D (r.tags 8 (r.others.map (·, .vec (c.headD 0)))))
  | passOffset {p n c r r'} (live : st.Live D p n r) (next : r.Next D st p n (.passOffset p n c) r') :
      Did st (.passOffset p n c) (st.putRun p n (some r'))
  | confirm {p n r old new} (live : st.Live D p n r) (step : r.step = 10) (rows : r.Rows old new) :
      Did st (.confirm p n) ((st.putRun p n none).tag D (r.tags 10 ((roles ∅ r.sets.2).map (·, .vec r.offset))))
  | store {p n offset Q r old new G s} (live : st.Live D p n r) (step : r.step = 7) (rows : r.Rows old new) (gen : (st.place p).gen = some G)
      (me : r.me.new = true) (sub : Q ⊆ r.sets.1) (size : old.threshold ≤ #Q) (heard : ∀ i ∈ Q, r.Hears D st 10 ⟨false, i⟩ (.vec offset))
      (sheet : s = ⟨r.rid, old, new, r.sets.2, r.seals, r.coin, r.rows, offset, G.key⟩) (free : (st.place p).rows.lookup (D.H (.sheet s)) = none) :
      Did st (.store p n offset Q) (st.withRow D p { st.place p with runs := update (st.place p).runs n none } new r.me.index
        (fun u => poly r.row ((D.at p).pt u)) s)
  | ask {p K j names own u G q} (member : st.Member D p own u G) (ok : K.Ok D) (line : (K.line j).isSome)
      (request : q = ⟨K, if K = own then u else 0, names, (p, (st.place p).count), (st.place p).toward p K j⟩) :
      Did st (.ask p K j names) (st.put p { (st.place p).keep [(K, j)] with asked := update (st.place p).asked (st.place p).count (some (q, j)) })
  | answer {p q j G ct a} (member : st.Member D p q.K j G) (toward : ct = (st.place p).toward p q.K q.asker)
      (claims : a.claims = (st.place p).rows.map fun y => (q.K, y.1, G.key)) (sent : a.ct = if q.Sends q.K j then some ct else none)
      (cells : ∀ y ∈ a.cells, q.Sends q.K j ∧ y.1 ∈ q.names ∧ ∃ v row s, (y.1, ⟨v, some (row, s)⟩) ∈ (st.place p).rows ∧
        y.2.2 = ⟨.prf ct.secret (D.H (.saltPad q p y.1 ct)), [saltOf D p s.rid q.K q.asker]⟩) :
      Did st (.answer p q) (((st.put p ((st.place p).keep (if q.Sends q.K j then [(q.K, q.asker)] else []))).wrap (a.cells.map (·.2.2))).tag D
        [(q.ct.open p, .answer q (if q.Sends q.K j then some ct.target else none) a)])
  | file {p n a K u G q j} {cells : List (T.Name × Cell T × Option (Key T))} (member : st.Member D p K u G) (asked : (st.place p).asked n = some (q, j))
      (tagged : st.Tagged D q.ct.secret (.answer q (a.ct.map fun _ => p) a)) (nodup : (a.claims.map (·.2.1)).Nodup) (own : ∀ y ∈ a.claims, y.1 = q.K)
      (wrapped : ∀ y ∈ a.cells, st.Wrapped D y.2.2)
      (filed : ∀ y ∈ cells, q.K = K ∧ ∃ ct ∈ a.ct, ∃ z ∈ a.cells, z.1 ∈ q.names ∧ y.1 = z.1 ∧
        y.2.2 = if z.2.2.stream = .prf (ct.open p) (D.H (.saltPad q q.ct.target z.1 ct)) then z.2.2.keys.head? else none) :
      Did st (.file p n a) (st.put p { st.place p with
        asked := update (st.place p).asked n none, claims := (st.place p).claims ++ a.claims.map fun y => (y.1, j, y.2)
        cells := fun name => update ((st.place p).cells name) j ((cells.lookup name).or ((st.place p).cells name j)) })
  | testCell {p s X j K u G c} (member : st.Member D p K u G) (key : s.key = G.key) (many : K.f + 1 ≤ #X)
      (claims : ∀ j ∈ X, (K, j, D.H (.sheet s), G.key) ∈ (st.place p).claims) (cell : (st.place p).cells (D.H (.sheet s)) j = some c)
      (meets : (∃ salt ∈ c.2, s.meets st j u salt c.1) ∨ s.meets st u j (saltOf D p s.rid K j) c.1) (comb : (D.at p).Comb s.coin c.1 = s.hat (D.at p) j u) :
      Did st (.testCell p s X j) st
  | mend {p s X Q K u G} (member : st.Member D p K u G) (key : s.key = G.key) (many : K.f + 1 ≤ #X)
      (claims : ∀ j ∈ X, (K, j, D.H (.sheet s), G.key) ∈ (st.place p).claims) (size : #Q = K.f + 1)
      (cells : ∀ j ∈ Q, ∃ c ∈ (st.place p).cells (D.H (.sheet s)) j, ((∃ salt ∈ c.2, s.meets st j u salt c.1) ∨ s.meets st u j (saltOf D p s.rid K j) c.1) ∧
        (D.at p).Comb s.coin c.1 = s.hat (D.at p) j u) (free : (st.place p).rows.lookup (D.H (.sheet s)) = none) :
      Did st (.mend p s X Q) (st.withRow D p (st.place p) K u
        (fun y => (D.at p).through Q (fun j => (((st.place p).cells (D.H (.sheet s)) j).map (·.1)).getD 0) ((D.at p).pt y)) s)
  | bare {p R su s j row} (admits : st.Admits D p su s j) (source : (st.place p).rows.lookup R = some row) (kind : s.kind = .whole) :
      Did st (.bare p R su) st
  | vouch {p R su c K j G s row} (member : st.Member D p K j G) (admits : st.Admits D p su s j) (source : (st.place p).rows.lookup R = some row)
      (kind : s.kind = .whole) (len : c.length = K.f + 1) :
      Did st (.vouch p R su c) (st.sign D p [.claim K j .loaded (D.H (.bare (D.H (.genesis G)) K R su (c.headD 0) (D.H (.rest c.tail))))])
  | holdBare {p R su shift rest Q K j G s kid} (member : st.Member D p K j G) (admits : st.Admits D p su s j) (sub : Q ⊆ s.L) (size : 2 * K.f + 1 ≤ #Q)
      (name : kid = D.H (.bare (D.H (.genesis G)) K R su shift rest)) (signed : ∀ l ∈ Q, st.Signed D K l (.claim K l .loaded kid)) :
      Did st (.holdBare p R su shift rest Q) (st.put p { st.place p with works := update (st.place p).works kid (some ⟨su, .shift R, shift⟩) })
  | drawSalt {p R su K j G s} (member : st.Member D p K j G) (admits : st.Admits D p su s j) (kind : s.kind ≠ .pairs)
      (source : ((st.place p).rows.lookup R).isSome) :
      Did st (.drawSalt p R su) (st.put p { st.place p with count := (st.place p).count + 1, salt := some ((p, (st.place p).count), R, su) })
  | sendTerm {p o K j G s nc row wire} (member : st.Member D p K j G) (admits : st.Admits D p o.su s j) (salt : (st.place p).salt = some (nc, o.source, o.su))
      (source : (st.place p).rows.lookup o.source = some row) (gen : o.gen = D.H (.genesis G)) (own : o.K = K) (nodup : o.preparers.Nodup)
      (sub : ∀ l ∈ o.preparers, l ∈ s.L) (size : 2 * (D.forest s.K s.kind s.L).degree + 1 ≤ o.preparers.length) (len : o.salts.length = o.preparers.length)
      (me : (j, nc) ∈ o.preparers.zip o.salts) :
      Did st (.sendTerm p o) (st.put p { st.place p with salt := none, loads := update (st.place p).loads (D.H (.order o)) (some { order := o, wire }) })
  | sendVerdict {p name e l s j own} (load : (st.place p).loads name = some l) (admits : st.Admits D p l.order.su s j) (last : l.last = none) :
      Did st (.sendVerdict p name e)
        (st.put p { st.place p with loads := update (st.place p).loads name (some { l with last := some (D.H (.chain name e), own) }) })
  | testPass {p name sum K j l g own} (sits : st.Sits D p K j) (load : (st.place p).loads name = some l) (last : l.last = some (g, own))
      (pass : sum + own = 0) : Did st (.testVerdict p name sum)
        ((st.put p { st.place p with loads := update (st.place p).loads name none }).sign D p [.claim K j .loaded (D.H (.padded g))])
  | testFail {p name sum K j l g own} (sits : st.Sits D p K j) (load : (st.place p).loads name = some l) (last : l.last = some (g, own))
      (fail : sum + own ≠ 0) : Did st (.testVerdict p name sum) (st.put p { st.place p with loads := update (st.place p).loads name none })
  | holdPadded {p o e Q K j G s kid} (member : st.Member D p K j G) (admits : st.Admits D p o.su s j) (kind : s.kind ≠ .pairs)
      (gen : o.gen = D.H (.genesis G)) (own : o.K = K) (sub : Q ⊆ o.preparers.toFinset) (size : K.f + 1 ≤ #Q)
      (name : kid = D.H (.padded (D.H (.chain (D.H (.order o)) e)))) (signed : ∀ l ∈ Q, st.Signed D K l (.claim K l .loaded kid)) :
      Did st (.holdPadded p o e Q) (st.put p { st.place p with works := update (st.place p).works kid (some ⟨o.su, .mask (D.H (.order o)), e⟩) })
  | grow {σ b} : Did st (.grow σ b) { st with chain := update st.chain σ (st.chain σ ++ [b]) }
  | see {p n} (low : (st.place p).view ≤ n) (high : n ≤ (st.chain (D.home p).1).length) : Did st (.see p n) (st.put p { st.place p with view := n })
  | erase {p K' R Q K j G} (member : st.Member D p K j G) (after : After (voters G.first ((st.chain K.setting).take (st.place p).view)) K K')
      (ok : K'.Ok D) (size : K'.threshold ≤ #Q) (claims : ∀ j ∈ Q, (K', j, R, G.key) ∈ (st.place p).claims) : Did st (.erase p K' R Q)
      { st.put p { seat := (st.place p).seat, gen := (st.place p).gen, gone := true, count := (st.place p).count, view := (st.place p).view } with
        past.triggers := (K.setting, K') :: st.past.triggers }
  | restart {p} : Did st (.restart p) (st.put p { st.place p with
      kept := fun _ _ => none, runs := fun _ => none, salt := none, loads := fun _ => none, asked := fun _ => none, cells := fun _ _ => none })
  | lose {p R} : Did st (.lose p R) { st.put p { st.place p with
      rows := (st.place p).rows.filter (·.1 ≠ R), firsts := update (st.place p).firsts R none } with past.lost := p :: st.past.lost }
  | look {key w} (knows : st.Knows D key) (other : ∀ g, w ≠ .weights g) : Did st (.look key w) st
  | openSeal {salt} (knows : st.Knows D salt) : Did st (.openSeal salt) st
  | weights {o e} (drawn : ∀ nc ∈ o.salts, D.named nc.1 = true ∨ nc.2 < (st.place nc.1).count) : Did st (.weights o e) st
  | showSeed {p su U s j} (admits : st.Admits D p su s j) (family : U ∈ (D.forest s.K s.kind s.L).family) (out : j ∉ U) (bad : ¬ s.K.bad D ∩ s.L ⊆ U) :
      Did st (.showSeed p su U) (st.show [s.node U])
  | unwrap {w} (sent : w ∈ st.logs.wraps) (knows : st.Knows D w.stream) : Did st (.unwrap w) (st.show w.keys)
  | sign {p n body K j} (sits : st.Sits D p K j) : Did st (.sign p n body) (st.sign D p [.claim K j (.other n) body])
  | point {p R K j G row} (member : st.Member D p K j G) (source : (st.place p).rows.lookup R = some row) : Did st (.point p R) st
  | piece {p kid U w s j} (work : (st.place p).works kid = some w) (admits : st.Admits D p w.su s j) (family : U ∈ (D.forest s.K s.kind s.L).family)
      (out : j ∉ U) : Did st (.piece p kid U) st
  | stream {p su U use s j} (admits : st.Admits D p su s j) (family : U ∈ (D.forest s.K s.kind s.L).family) (out : j ∉ U)
      (readable : Readable D C s U use) : Did st (.stream p su U use) st
  | link {p su l n s j} (admits : st.Admits D p su s j) (other : l ∈ s.L.erase j) : Did st (.link p su l n) st

end KeyMoves
