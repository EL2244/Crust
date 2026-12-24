import Small.TopDef
import OnProgram.Entry
/-! The procedures of the program, by the keys of their names. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang

def binEntries : List Proc := OnProgram.entries
def srcBin : Source where
  E := List.zip [
  118083572688238, 1936287598, 32485515276021109, 487301145451, 8175556574285098357, 130178083284601] binEntries
  L := [
  (1935764837, Code.same), (7630704, PCode.top), (8463219585207332468, PCode.use_hint), (439737213803, PCode.fback),
  (8461824313457848624, PCode.unpack10), (7760238, Code.vin), (129117058592372, PCode.unhint), (483006886198, PCode.put16),
  (123597941846326, PCode.pick16), (127961762443574, PCode.take16), (28834058417169779, PCode.fplaces),
  (126225985629339850264112236, PCode.hidden_ball), (535793276225193813046131, PCode.quiet_pass), (422960263791, Code.bzero),
  (112603010003816, PCode.finish), (500086104428, PCode.total), (110403852330354, PCode.differ), (6709618, PCode.far),
  (114802033976676, PCode.hinted), (1869968437, PCode.out5), (465726550321, PCode.low11),
  (30153573067446165712073748084, PCode.answer_joint), (7813595160115768435, PCode.lowfails), (114801915736369, PCode.high11),
  (119199946256689, PCode.lift11), (439754782060, PCode.fcmul), (512071776070327018810996, PCode.lows_joint),
  (508859609711, Code.vzero), (2055687593042607434860, PCode.open_ball), (131333144720436, PCode.wrap44), (1718906736, PCode.ftop),
  (1953460339, PCode.tops), (8461824313457848632, PCode.unpack18), (1835103083, PCode.mask), (1834256857307608478831, PCode.commit_to),
  (535793275652348254974835, PCode.quick_pass), (119225631126322, Code.load32), (119225631127092, Code.load64),
  (8461824313457848627, PCode.unpack13), (1718514804, PCode.fntt), (439939789939, PCode.fntts), (457135713908, PCode.joint),
  (129117192282987, Code.unpack), (33054001224444723, PCode.unpack3), (32481100117144691, PCode.secrets),
  (32485515276676711, PCode.signing), (422575042681, Code.bcopy), (495807392116, PCode.split), (1886156147, PCode.plus),
  (1717658724, PCode.fadd), (1718578276, PCode.fold), (7089056601673396836, PCode.backward), (1718775671, PCode.frow),
  (1836019316, PCode.mont), (439956436072, PCode.forth), (439721227628, PCode.famul), (439720501618, PCode.fabar),
  (465726563698, PCode.lower), (1953854062, PCode.turn), (439805439853, PCode.ffrom), (1885430635, Code.pack),
  (439854986344, PCode.fifth), (508474388601, Code.vcopy), (27707097871574372, PCode.bounded), (119225631126068, PCode.load24),
  (33053971244348013, PCode.uniform), (111567955914340, PCode.expand)]
  H := [
  (545219998435105577201253, Kp.store_lane), (139557429845794664504189284, Kp.sponge_read),
  (2341385144927743778329071561570917, Kp.sponge_squeeze), (7738700813193404262, Kp.keccak_f),
  (545146210335135408615282, Kp.sponge_xor), (9146035722373999114242269082210, Kp.sponge_absorb),
  (544997626729385495519025, hasher .shake256 1), (544997626729385495519026, hasher .shake256 2),
  (544997626729385495519027, hasher .shake256 3), (544997626729381150351154, hasher .shake128 2)]

end Small
