# flood.py: the flood control is a draw (three notes, about half the gaps lost); eight tries each way
import sys; sys.argv[1:]=['999','1']
from attacks import *
a=sum(bool(flood()) for _ in range(8)); OFF.add('room'); print('flood wins, of 8: rule on',a,'out',sum(bool(flood()) for _ in range(8)))
